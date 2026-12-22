/*
 * nmms_parse.c — JSON-to-NMMS AST parsers and language validators matching Main.lean.
 */

#include "nmms_internal.h"
#include <stdio.h>
#include <string.h>

static bool jstr_eq(nmms_str_t s, const char *lit) {
    size_t n = strlen(lit);
    return s.len == n && memcmp(s.data, lit, n) == 0;
}

int nmms_parse_str_list(nmms_arena_t *a, const nmms_json_t *j, nmms_str_t **out,
                        size_t *out_len, char *err) {
    if (j == NULL || j->type != NMMS_J_ARR) {
        snprintf(err, NMMS_ERR_CAP, "array expected");
        return -1;
    }
    nmms_str_t *xs = NULL;
    if (j->len > 0u) {
        xs = (nmms_str_t *)nmms_arena_alloc(a, j->len * sizeof(nmms_str_t));
        if (xs == NULL) {
            snprintf(err, NMMS_ERR_CAP, "out of memory");
            return -1;
        }
        for (size_t i = 0; i < j->len; i++) {
            if (j->items[i]->type != NMMS_J_STR) {
                snprintf(err, NMMS_ERR_CAP, "string expected");
                return -1;
            }
            xs[i] = j->items[i]->sval;
        }
    }
    *out = xs;
    *out_len = j->len;
    return 0;
}

static int opt_str_list(nmms_arena_t *a, const nmms_json_t *obj, const char *key,
                        nmms_str_t **out, size_t *out_len, char *err) {
    const nmms_json_t *v = nmms_json_field(obj, key);
    if (v == NULL) {
        *out = NULL;
        *out_len = 0u;
        return 0;
    }
    return nmms_parse_str_list(a, v, out, out_len, err);
}

int nmms_parse_formula(nmms_arena_t *a, const nmms_json_t *j, const nmms_formula_t **out,
                       char *err) {
    if (j == NULL || j->type != NMMS_J_OBJ || j->len != 1u) {
        snprintf(err, NMMS_ERR_CAP,
                 "not a formula (an object with exactly one key: atom, neg, conj, disj or impl)");
        return -1;
    }
    nmms_str_t k = j->kvs[0].key;
    const nmms_json_t *v = j->kvs[0].val;
    nmms_formula_t *f = (nmms_formula_t *)nmms_arena_alloc(a, sizeof(*f));
    if (f == NULL) {
        snprintf(err, NMMS_ERR_CAP, "out of memory");
        return -1;
    }
    memset(f, 0, sizeof(*f));
    if (jstr_eq(k, "atom")) {
        if (v->type != NMMS_J_STR) {
            snprintf(err, NMMS_ERR_CAP, "atom must be a string");
            return -1;
        }
        f->kind = NMMS_ATOM;
        f->atom = v->sval;
        *out = f;
        return 0;
    }
    if (jstr_eq(k, "neg")) {
        f->kind = NMMS_NEG;
        if (nmms_parse_formula(a, v, &f->left, err) != 0) {
            return -1;
        }
        *out = f;
        return 0;
    }
    if (jstr_eq(k, "conj")) {
        f->kind = NMMS_CONJ;
    } else if (jstr_eq(k, "disj")) {
        f->kind = NMMS_DISJ;
    } else if (jstr_eq(k, "impl")) {
        f->kind = NMMS_IMPL;
    } else {
        snprintf(err, NMMS_ERR_CAP,
                 "not a formula (an object with exactly one key: atom, neg, conj, disj or impl)");
        return -1;
    }
    if (v->type != NMMS_J_ARR || v->len != 2u) {
        snprintf(err, NMMS_ERR_CAP, "binary connective needs two operands");
        return -1;
    }
    if (nmms_parse_formula(a, v->items[0], &f->left, err) != 0
        || nmms_parse_formula(a, v->items[1], &f->right, err) != 0) {
        return -1;
    }
    *out = f;
    return 0;
}

static int parse_excl_pairs(nmms_arena_t *a, const nmms_json_t *u, nmms_excl_pair_t **out,
                            size_t *out_len, char *err) {
    const nmms_json_t *pj = nmms_json_field(u, "pairs");
    if (pj == NULL) {
        *out = NULL;
        *out_len = 0u;
        return 0;
    }
    if (pj->type != NMMS_J_ARR) {
        snprintf(err, NMMS_ERR_CAP, "unless.pairs must be an array");
        return -1;
    }
    nmms_excl_pair_t *ps = NULL;
    if (pj->len > 0u) {
        ps = (nmms_excl_pair_t *)nmms_arena_alloc(a, pj->len * sizeof(nmms_excl_pair_t));
        if (ps == NULL) {
            snprintf(err, NMMS_ERR_CAP, "out of memory");
            return -1;
        }
    }
    for (size_t i = 0; i < pj->len; i++) {
        const nmms_json_t *p = pj->items[i];
        if (p->type != NMMS_J_OBJ) {
            snprintf(err, NMMS_ERR_CAP, "unless.pairs entry must be an object");
            return -1;
        }
        nmms_str_t *x = NULL, *y = NULL;
        size_t xlen = 0, ylen = 0;
        if (opt_str_list(a, p, "antecedent", &x, &xlen, err) != 0
            || opt_str_list(a, p, "consequent", &y, &ylen, err) != 0) {
            return -1;
        }
        if (xlen == 0u && ylen == 0u) {
            snprintf(err, NMMS_ERR_CAP, "an exclusion pair needs at least one atom");
            return -1;
        }
        ps[i] = (nmms_excl_pair_t){x, xlen, y, ylen};
    }
    *out = ps;
    *out_len = pj->len;
    return 0;
}

static int parse_robustness(nmms_arena_t *a, const nmms_json_t *j, nmms_entry_t *e, char *err) {
    nmms_str_t kind = {"exact", 5u};
    const nmms_json_t *u = NULL;
    if (j == NULL || j->type == NMMS_J_NULL) {
        /* defaults */
    } else if (j->type == NMMS_J_STR) {
        kind = j->sval;
    } else if (j->type == NMMS_J_OBJ) {
        const nmms_json_t *kj = nmms_json_field(j, "kind");
        if (kj != NULL) {
            if (kj->type != NMMS_J_STR) {
                snprintf(err, NMMS_ERR_CAP, "robustness kind must be a string");
                return -1;
            }
            kind = kj->sval;
        }
        u = nmms_json_field(j, "unless");
    } else {
        snprintf(err, NMMS_ERR_CAP, "robustness must be a string or an object");
        return -1;
    }
    nmms_guard_t g;
    memset(&g, 0, sizeof(g));
    if (u != NULL && u->type != NMMS_J_NULL) {
        if (u->type != NMMS_J_OBJ) {
            snprintf(err, NMMS_ERR_CAP, "unless must be an object");
            return -1;
        }
        nmms_str_t *left = NULL, *right = NULL;
        nmms_excl_pair_t *pairs = NULL;
        if (opt_str_list(a, u, "antecedent", &left, &g.left_len, err) != 0
            || opt_str_list(a, u, "consequent", &right, &g.right_len, err) != 0
            || parse_excl_pairs(a, u, &pairs, &g.pairs_len, err) != 0) {
            return -1;
        }
        g.left = left;
        g.right = right;
        g.pairs = pairs;
    }
    bool has_def = (g.left_len > 0u || g.right_len > 0u || g.pairs_len > 0u);
    if (jstr_eq(kind, "guarded")) {
        e->rob_kind = NMMS_ROB_GUARDED;
        e->guard = g;
        return 0;
    }
    if (jstr_eq(kind, "exact") || jstr_eq(kind, "monotone")) {
        if (has_def) {
            snprintf(err, NMMS_ERR_CAP,
                     "defeaters (unless) are only meaningful for guarded entries, not %.*s",
                     (int)kind.len, kind.data);
            return -1;
        }
        e->rob_kind = jstr_eq(kind, "exact") ? NMMS_ROB_EXACT : NMMS_ROB_MONOTONE;
        return 0;
    }
    snprintf(err, NMMS_ERR_CAP, "unknown robustness kind %.*s", (int)kind.len, kind.data);
    return -1;
}

static int parse_base_entry(nmms_arena_t *a, const nmms_json_t *ej, nmms_entry_t *entry,
                            nmms_q01_t *w_out, bool *has_w, char *err) {
    if (ej->type != NMMS_J_OBJ) {
        snprintf(err, NMMS_ERR_CAP, "object expected");
        return -1;
    }
    memset(entry, 0, sizeof(*entry));
    nmms_str_t *ant = NULL, *con = NULL;
    if (nmms_parse_str_list(a, nmms_json_field(ej, "antecedent"), &ant, &entry->ant_len, err) != 0
        || nmms_parse_str_list(a, nmms_json_field(ej, "consequent"), &con, &entry->con_len, err) != 0) {
        return -1;
    }
    entry->ant = ant;
    entry->con = con;
    if (parse_robustness(a, nmms_json_field(ej, "robustness"), entry, err) != 0) {
        return -1;
    }
    const nmms_json_t *wj = nmms_json_field(ej, "weight");
    if (wj == NULL || wj->type == NMMS_J_NULL) {
        *has_w = false;
        return 0;
    }
    if (wj->type != NMMS_J_STR) {
        snprintf(err, NMMS_ERR_CAP, "a weight must be a string \"n/d\" of digits");
        return -1;
    }
    if (nmms_q01_parse(wj->sval.data, wj->sval.len, w_out, err, NMMS_ERR_CAP) != 0) {
        return -1;
    }
    *has_w = true;
    return 0;
}

int nmms_parse_base(nmms_arena_t *a, const nmms_json_t *j, nmms_parsed_base_t *out, char *err) {
    memset(out, 0, sizeof(*out));
    const nmms_json_t *cs = nmms_json_field(j, "consequences");
    if (cs == NULL) {
        snprintf(err, NMMS_ERR_CAP, "base needs a \"consequences\" array");
        return -1;
    }
    if (cs->type != NMMS_J_ARR) {
        snprintf(err, NMMS_ERR_CAP, "array expected");
        return -1;
    }
    const nmms_json_t *lj = nmms_json_field(j, "language");
    if (lj != NULL && lj->type != NMMS_J_NULL) {
        if (nmms_parse_str_list(a, lj, &out->language, &out->lang_len, err) != 0) {
            return -1;
        }
        out->has_language = true;
    }
    out->len = cs->len;
    if (cs->len > 0u) {
        out->entries = (nmms_entry_t *)nmms_arena_alloc(a, cs->len * sizeof(nmms_entry_t));
        out->weights = (nmms_q01_t *)nmms_arena_alloc(a, cs->len * sizeof(nmms_q01_t));
        out->has_weight = (bool *)nmms_arena_alloc(a, cs->len * sizeof(bool));
        if (!out->entries || !out->weights || !out->has_weight) {
            snprintf(err, NMMS_ERR_CAP, "out of memory");
            return -1;
        }
    }
    for (size_t i = 0; i < cs->len; i++) {
        if (parse_base_entry(a, cs->items[i], &out->entries[i],
                             &out->weights[i], &out->has_weight[i], err) != 0) {
            return -1;
        }
    }
    for (size_t i = 0; i < out->len; i++) {
        const nmms_entry_t *e = &out->entries[i];
        if (nmms_check_lang_atoms(out, "the base", e->ant, e->ant_len, err) != 0
            || nmms_check_lang_atoms(out, "the base", e->con, e->con_len, err) != 0) {
            return -1;
        }
        for (size_t k = i + 1u; k < out->len; k++) {
            const nmms_entry_t *e2 = &out->entries[k];
            if (nmms_str_set_eq(e->ant, e->ant_len, e2->ant, e2->ant_len)
                && nmms_str_set_eq(e->con, e->con_len, e2->con, e2->con_len)) {
                snprintf(err, NMMS_ERR_CAP, "the base lists a pair more than once");
                return -1;
            }
        }
    }
    return 0;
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
    nmms_cert_t *c = (nmms_cert_t *)nmms_arena_alloc(a, sizeof(*c));
    if (c == NULL) {
        snprintf(err, NMMS_ERR_CAP, "out of memory");
        return -1;
    }
    memset(c, 0, sizeof(*c));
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
                     (int)k.len, k.data);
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
    nmms_cert_t *node = (nmms_cert_t *)nmms_arena_alloc(a, sizeof(*node));
    if (node == NULL) {
        snprintf(err, NMMS_ERR_CAP, "out of memory");
        return -1;
    }
    memset(node, 0, sizeof(*node));
    node->left = left;
    node->principal = phi;
    node->keep = keep;
    if (parse_cert_premises(a, nmms_json_field(j, "premises"), node, err) != 0) {
        return -1;
    }
    *out = node;
    return 0;
}

/* --------------------------------------------------------------------------
 * Language membership validators
 * -------------------------------------------------------------------------- */

int nmms_check_lang_atoms(const nmms_parsed_base_t *pb, const char *what,
                          const nmms_str_t *atoms, size_t len, char *err) {
    if (!pb->has_language) {
        return 0;
    }
    for (size_t i = 0; i < len; i++) {
        bool found = false;
        for (size_t j = 0; j < pb->lang_len; j++) {
            if (nmms_str_eq(atoms[i], pb->language[j])) {
                found = true;
                break;
            }
        }
        if (!found) {
            snprintf(err, NMMS_ERR_CAP, "atom %.*s in %s is not in the base's language",
                     (int)atoms[i].len, atoms[i].data, what);
            return -1;
        }
    }
    return 0;
}

static int check_lang_formula(const nmms_parsed_base_t *pb, const char *what,
                              const nmms_formula_t *f, char *err) {
    if (f->kind == NMMS_ATOM) {
        return nmms_check_lang_atoms(pb, what, &f->atom, 1u, err);
    }
    if (check_lang_formula(pb, what, f->left, err) != 0) {
        return -1;
    }
    if (f->kind != NMMS_NEG) {
        return check_lang_formula(pb, what, f->right, err);
    }
    return 0;
}

int nmms_check_lang_formulas(const nmms_parsed_base_t *pb, const char *what,
                             const nmms_formula_t *const *fs, size_t len, char *err) {
    if (!pb->has_language) {
        return 0;
    }
    for (size_t i = 0; i < len; i++) {
        if (check_lang_formula(pb, what, fs[i], err) != 0) {
            return -1;
        }
    }
    return 0;
}

int nmms_check_lang_cert(const nmms_parsed_base_t *pb, const nmms_cert_t *c, char *err) {
    if (!pb->has_language || c == NULL || c->is_ax) {
        return 0;
    }
    if (check_lang_formula(pb, "the certificate", c->principal, err) != 0) {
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
