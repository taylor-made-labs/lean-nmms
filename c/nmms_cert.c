/*
 * nmms_cert.c — Proof-tree certificate parser, language check, and verifier
 *               matching LeanNmms/Certificate.lean and Main.lean.
 */

#include "nmms_internal.h"
#include <stdio.h>
#include <string.h>

static bool jstr_eq(nmms_str_t s, const char *lit) {
    size_t n = strlen(lit);
    return s.len == n && (n == 0u || memcmp(s.data, lit, n) == 0);
}

static int clamp_err_len(size_t n) {
    return (int)(n < NMMS_ERR_CAP ? n : NMMS_ERR_CAP);
}

static int rule_arity(bool left, const nmms_formula_t *phi) {
    switch (phi->kind) {
    case NMMS_ATOM: return -1;
    case NMMS_NEG:  return 1;
    case NMMS_IMPL: return left ? 3 : 1;
    case NMMS_CONJ: return left ? 1 : 3;
    case NMMS_DISJ: return left ? 3 : 1;
    }
    return -1;
}

/* --------------------------------------------------------------------------
 * Certificate JSON parser
 * -------------------------------------------------------------------------- */

static int parse_cert_ax(nmms_arena_t *a, const nmms_json_t *j, const nmms_json_t *axv,
                         const nmms_cert_t **out, char *err) {
    if (axv->type != NMMS_J_BOOL || !axv->bval) {
        snprintf(err, NMMS_ERR_CAP, "\"ax\" must be true");
        return -1;
    }
    if (nmms_json_field(j, "side") != NULL) {
        snprintf(err, NMMS_ERR_CAP, "a certificate node has \"ax\" or \"side\", not both");
        return -1;
    }
    if (j->len != 1u) {
        snprintf(err, NMMS_ERR_CAP, "an \"ax\" leaf has no other keys");
        return -1;
    }
    nmms_cert_t *c = (nmms_cert_t *)nmms_arena_calloc(a, 1u, sizeof(*c));
    if (c == NULL) {
        snprintf(err, NMMS_ERR_CAP, "out of memory");
        return -1;
    }
    c->is_ax = true;
    *out = c;
    return 0;
}

static int parse_cert_side(const nmms_json_t *j, bool *left_out, char *err) {
    for (size_t i = 0; i < j->len; i++) {
        nmms_str_t k = j->kvs[i].key;
        if (!jstr_eq(k, "side") && !jstr_eq(k, "principal")
            && !jstr_eq(k, "keep") && !jstr_eq(k, "premises")) {
            snprintf(err, NMMS_ERR_CAP, "unknown key %.*s in a certificate node",
                     clamp_err_len(k.len), k.data);
            nmms_utf8_trunc(err);
            return -1;
        }
    }
    const nmms_json_t *sj = nmms_json_field(j, "side");
    if (sj == NULL) {
        snprintf(err, NMMS_ERR_CAP, "a certificate node needs \"ax\": true or a \"side\"");
        return -1;
    }
    if (sj->type == NMMS_J_STR && jstr_eq(sj->sval, "L")) {
        *left_out = true;
        return 0;
    }
    if (sj->type == NMMS_J_STR && jstr_eq(sj->sval, "R")) {
        *left_out = false;
        return 0;
    }
    snprintf(err, NMMS_ERR_CAP, "certificate side must be \"L\" or \"R\"");
    return -1;
}

static int parse_cert_premises(nmms_arena_t *a, const nmms_json_t *pj, nmms_cert_t *node,
                               char *err) {
    if (pj == NULL || pj->type != NMMS_J_ARR) {
        snprintf(err, NMMS_ERR_CAP, "array expected");
        return -1;
    }
    for (size_t i = 0; i < pj->len; i++) {
        const nmms_cert_t *sub = NULL;
        if (nmms_parse_cert(a, pj->items[i], &sub, err) != 0) {
            return -1;
        }
        if (i < 3u) {
            node->c[i] = sub;
        }
    }
    int ar = rule_arity(node->left, node->principal);
    if (ar < 0) {
        snprintf(err, NMMS_ERR_CAP,
                 "the principal of a rule node must be a complex sentence (an atom has no rule)");
        return -1;
    }
    if (pj->len != (size_t)ar) {
        snprintf(err, NMMS_ERR_CAP, "certificate node needs %d premises, got %zu", ar, pj->len);
        return -1;
    }
    return 0;
}

int nmms_parse_cert(nmms_arena_t *a, const nmms_json_t *j, const nmms_cert_t **out, char *err) {
    if (j == NULL || j->type != NMMS_J_OBJ) {
        snprintf(err, NMMS_ERR_CAP, "a certificate node must be an object");
        return -1;
    }
    const nmms_json_t *axv = nmms_json_field(j, "ax");
    if (axv != NULL) {
        return parse_cert_ax(a, j, axv, out, err);
    }
    bool left = false;
    const nmms_formula_t *phi = NULL;
    if (parse_cert_side(j, &left, err) != 0
        || nmms_parse_formula(a, nmms_json_field(j, "principal"), &phi, err) != 0) {
        return -1;
    }
    bool keep = false;
    const nmms_json_t *kj = nmms_json_field(j, "keep");
    if (kj != NULL) {
        if (kj->type != NMMS_J_BOOL) {
            snprintf(err, NMMS_ERR_CAP, "keep must be a boolean");
            return -1;
        }
        keep = kj->bval;
    }
    nmms_cert_t *node = (nmms_cert_t *)nmms_arena_calloc(a, 1u, sizeof(*node));
    if (node == NULL) {
        snprintf(err, NMMS_ERR_CAP, "out of memory");
        return -1;
    }
    node->left = left;
    node->principal = phi;
    node->keep = keep;
    if (parse_cert_premises(a, nmms_json_field(j, "premises"), node, err) != 0) {
        return -1;
    }
    *out = node;
    return 0;
}

int nmms_check_lang_cert(const nmms_parsed_base_t *pb, const nmms_cert_t *c, char *err) {
    if (!pb->has_language || c == NULL || c->is_ax) {
        return 0;
    }
    if (nmms_check_lang_formulas(pb, "the certificate", &c->principal, 1u, err) != 0) {
        return -1;
    }
    int ar = rule_arity(c->left, c->principal);
    for (int i = 0; i < ar; i++) {
        if (nmms_check_lang_cert(pb, c->c[i], err) != 0) {
            return -1;
        }
    }
    return 0;
}

/* --------------------------------------------------------------------------
 * Certificate premise construction & verification (keep: true / false)
 * -------------------------------------------------------------------------- */

static const nmms_formula_t **prepend1(nmms_arena_t *a, const nmms_formula_t *f,
                                       const nmms_formula_t *const *rest, size_t rlen) {
    if (rlen > SIZE_MAX - 1u) {
        a->oom = 1;
        return NULL;
    }
    const nmms_formula_t **out = (const nmms_formula_t **)nmms_arena_calloc(
        a, rlen + 1u, sizeof(const nmms_formula_t *));
    if (out == NULL) {
        return NULL;
    }
    out[0] = f;
    if (rlen > 0u) {
        memcpy(out + 1u, rest, rlen * sizeof(const nmms_formula_t *));
    }
    return out;
}

static const nmms_formula_t **prepend2(nmms_arena_t *a, const nmms_formula_t *f1,
                                       const nmms_formula_t *f2,
                                       const nmms_formula_t *const *rest, size_t rlen) {
    if (rlen > SIZE_MAX - 2u) {
        a->oom = 1;
        return NULL;
    }
    const nmms_formula_t **out = (const nmms_formula_t **)nmms_arena_calloc(
        a, rlen + 2u, sizeof(const nmms_formula_t *));
    if (out == NULL) {
        return NULL;
    }
    out[0] = f1;
    out[1] = f2;
    if (rlen > 0u) {
        memcpy(out + 2u, rest, rlen * sizeof(const nmms_formula_t *));
    }
    return out;
}

static const nmms_formula_t **build_ctx(nmms_arena_t *a, const nmms_formula_t *const *side,
                                        size_t len, const nmms_formula_t *phi,
                                        bool keep, size_t *out_len) {
    if (keep) {
        *out_len = len;
        return (const nmms_formula_t **)side;
    }
    const nmms_formula_t **out = (const nmms_formula_t **)nmms_arena_calloc(
        a, len, sizeof(const nmms_formula_t *));
    if (out == NULL) {
        return NULL;
    }
    size_t n = 0;
    for (size_t i = 0; i < len; i++) {
        if (!nmms_formula_eq(side[i], phi)) {
            out[n++] = side[i];
        }
    }
    *out_len = n;
    return out;
}

static int build_premises_left(nmms_arena_t *a, const nmms_sequent_t *seq,
                               const nmms_formula_t *phi, const nmms_formula_t *const *ctx,
                               size_t clen, nmms_sequent_t out[3]) {
    if (phi->kind == NMMS_NEG) {
        out[0] = (nmms_sequent_t){ctx, clen, prepend1(a, phi->left, seq->con, seq->con_len),
                                  seq->con_len + 1u};
        return (out[0].con != NULL) ? 1 : -1;
    }
    if (phi->kind == NMMS_CONJ) {
        out[0] = (nmms_sequent_t){prepend2(a, phi->left, phi->right, ctx, clen), clen + 2u,
                                  seq->con, seq->con_len};
        return (out[0].ant != NULL) ? 1 : -1;
    }
    if (phi->kind == NMMS_DISJ) {
        out[0] = (nmms_sequent_t){prepend1(a, phi->left, ctx, clen), clen + 1u,
                                  seq->con, seq->con_len};
        out[1] = (nmms_sequent_t){prepend1(a, phi->right, ctx, clen), clen + 1u,
                                  seq->con, seq->con_len};
        out[2] = (nmms_sequent_t){prepend2(a, phi->left, phi->right, ctx, clen), clen + 2u,
                                  seq->con, seq->con_len};
        return (out[0].ant && out[1].ant && out[2].ant) ? 3 : -1;
    }
    if (phi->kind == NMMS_IMPL) {
        const nmms_formula_t **a_con = prepend1(a, phi->left, seq->con, seq->con_len);
        const nmms_formula_t **b_ant = prepend1(a, phi->right, ctx, clen);
        if (!a_con || !b_ant) {
            return -1;
        }
        out[0] = (nmms_sequent_t){ctx, clen, a_con, seq->con_len + 1u};
        out[1] = (nmms_sequent_t){b_ant, clen + 1u, seq->con, seq->con_len};
        out[2] = (nmms_sequent_t){b_ant, clen + 1u, a_con, seq->con_len + 1u};
        return 3;
    }
    return 0;
}

static int build_premises_right(nmms_arena_t *a, const nmms_sequent_t *seq,
                                const nmms_formula_t *phi, const nmms_formula_t *const *ctx,
                                size_t clen, nmms_sequent_t out[3]) {
    if (phi->kind == NMMS_NEG) {
        out[0] = (nmms_sequent_t){prepend1(a, phi->left, seq->ant, seq->ant_len),
                                  seq->ant_len + 1u, ctx, clen};
        return (out[0].ant != NULL) ? 1 : -1;
    }
    if (phi->kind == NMMS_IMPL) {
        out[0] = (nmms_sequent_t){prepend1(a, phi->left, seq->ant, seq->ant_len),
                                  seq->ant_len + 1u, prepend1(a, phi->right, ctx, clen),
                                  clen + 1u};
        return (out[0].ant && out[0].con) ? 1 : -1;
    }
    if (phi->kind == NMMS_DISJ) {
        out[0] = (nmms_sequent_t){seq->ant, seq->ant_len,
                                  prepend2(a, phi->left, phi->right, ctx, clen), clen + 2u};
        return (out[0].con != NULL) ? 1 : -1;
    }
    if (phi->kind == NMMS_CONJ) {
        out[0] = (nmms_sequent_t){seq->ant, seq->ant_len,
                                  prepend1(a, phi->left, ctx, clen), clen + 1u};
        out[1] = (nmms_sequent_t){seq->ant, seq->ant_len,
                                  prepend1(a, phi->right, ctx, clen), clen + 1u};
        out[2] = (nmms_sequent_t){seq->ant, seq->ant_len,
                                  prepend2(a, phi->left, phi->right, ctx, clen), clen + 2u};
        return (out[0].con && out[1].con && out[2].con) ? 3 : -1;
    }
    return 0;
}

static int build_cert_premises(nmms_arena_t *a, const nmms_sequent_t *seq,
                               const nmms_cert_t *cert, nmms_sequent_t out[3]) {
    size_t clen = 0;
    if (cert->left) {
        const nmms_formula_t **ctx = build_ctx(a, seq->ant, seq->ant_len,
                                               cert->principal, cert->keep, &clen);
        if (ctx == NULL) {
            return -1;
        }
        return build_premises_left(a, seq, cert->principal, ctx, clen, out);
    }
    const nmms_formula_t **ctx = build_ctx(a, seq->con, seq->con_len,
                                           cert->principal, cert->keep, &clen);
    if (ctx == NULL) {
        return -1;
    }
    return build_premises_right(a, seq, cert->principal, ctx, clen, out);
}

int nmms_check_cert(nmms_arena_t *a, const nmms_compiled_base_t *cb,
                    const nmms_cert_t *cert, const nmms_sequent_t *seq) {
    if (a->limit_hit) {
        return NMMS_ERR_LIMIT;
    }
    if (a->oom) {
        return NMMS_ERR_OOM;
    }
    if (cert->is_ax) {
        bool ok = nmms_axiom_check(a, cb, seq);
        return a->limit_hit ? NMMS_ERR_LIMIT : (a->oom ? NMMS_ERR_OOM : (ok ? 1 : 0));
    }
    const nmms_formula_t *const *side = cert->left ? seq->ant : seq->con;
    size_t slen = cert->left ? seq->ant_len : seq->con_len;
    bool in_side = (cert->principal->kind != NMMS_ATOM)
                   && nmms_formula_in_b(a, cert->principal, side, slen);
    if (a->limit_hit || !nmms_arena_charge(a, 1u + (uint64_t)slen)) {
        return NMMS_ERR_LIMIT;
    }
    if (!in_side) {
        return 0;
    }
    nmms_arena_mark_t mark = nmms_arena_mark(a);
    nmms_sequent_t prems[3];
    int n = build_cert_premises(a, seq, cert, prems);
    if (n <= 0) {
        nmms_arena_reset(a, mark);
        return a->oom ? NMMS_ERR_OOM : 0;
    }
    int rc = 1;
    for (int i = 0; i < n; i++) {
        int sub = nmms_check_cert(a, cb, cert->c[i], &prems[i]);
        if (sub != 1) {
            rc = sub;
            break;
        }
    }
    nmms_arena_reset(a, mark);
    return a->limit_hit ? NMMS_ERR_LIMIT : (a->oom ? NMMS_ERR_OOM : rc);
}
