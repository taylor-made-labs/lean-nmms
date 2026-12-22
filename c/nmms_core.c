/*
 * nmms_core.c — NMMS rule decomposition, non-backtracking fastProve, findRefute + refute,
 *               certificate checker, possibilistic degree?, and closure verification.
 */

#include "nmms_internal.h"
#include <stdio.h>
#include <string.h>

static size_t formula_conn(const nmms_formula_t *f) {
    if (f->kind == NMMS_ATOM) {
        return 0u;
    }
    if (f->kind == NMMS_NEG) {
        return 1u + formula_conn(f->left);
    }
    return 1u + formula_conn(f->left) + formula_conn(f->right);
}

static size_t seq_measure(const nmms_sequent_t *seq) {
    size_t m = 0;
    for (size_t i = 0; i < seq->ant_len; i++) {
        m += formula_conn(seq->ant[i]);
    }
    for (size_t i = 0; i < seq->con_len; i++) {
        m += formula_conn(seq->con[i]);
    }
    return m;
}

/* --------------------------------------------------------------------------
 * Premise construction matching LeanNmms/Decide.lean & Certificate.lean
 * -------------------------------------------------------------------------- */

static const nmms_formula_t **prepend1(nmms_arena_t *a, const nmms_formula_t *f,
                                       const nmms_formula_t *const *rest, size_t rlen) {
    const nmms_formula_t **out = (const nmms_formula_t **)nmms_arena_alloc(
        a, (rlen + 1u) * sizeof(const nmms_formula_t *));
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
    const nmms_formula_t **out = (const nmms_formula_t **)nmms_arena_alloc(
        a, (rlen + 2u) * sizeof(const nmms_formula_t *));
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
    const nmms_formula_t **out = (const nmms_formula_t **)nmms_arena_alloc(
        a, len * sizeof(const nmms_formula_t *));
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

typedef struct {
    bool left;
    bool keep;
    const nmms_formula_t *phi;
} rule_spec_t;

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

static int build_premises(nmms_arena_t *a, const nmms_sequent_t *seq,
                          rule_spec_t spec, nmms_sequent_t out[3]) {
    size_t clen = 0;
    if (spec.left) {
        const nmms_formula_t **ctx = build_ctx(a, seq->ant, seq->ant_len,
                                               spec.phi, spec.keep, &clen);
        if (ctx == NULL) {
            return -1;
        }
        return build_premises_left(a, seq, spec.phi, ctx, clen, out);
    }
    const nmms_formula_t **ctx = build_ctx(a, seq->con, seq->con_len,
                                           spec.phi, spec.keep, &clen);
    if (ctx == NULL) {
        return -1;
    }
    return build_premises_right(a, seq, spec.phi, ctx, clen, out);
}

/* --------------------------------------------------------------------------
 * fastProve, findRefute + refute, and certificate check
 * -------------------------------------------------------------------------- */

static bool pick_complex(const nmms_sequent_t *seq, bool *left_out,
                         const nmms_formula_t **phi_out) {
    for (size_t i = 0; i < seq->ant_len; i++) {
        if (seq->ant[i]->kind != NMMS_ATOM) {
            *left_out = true;
            *phi_out = seq->ant[i];
            return true;
        }
    }
    for (size_t i = 0; i < seq->con_len; i++) {
        if (seq->con[i]->kind != NMMS_ATOM) {
            *left_out = false;
            *phi_out = seq->con[i];
            return true;
        }
    }
    return false;
}

typedef struct {
    nmms_step_t *items;
    size_t len;
    size_t cap;
} step_trace_t;

static bool fast_prove_rec(nmms_arena_t *a, const nmms_compiled_base_t *cb,
                           const nmms_sequent_t *seq, step_trace_t *trace) {
    bool left = false;
    const nmms_formula_t *phi = NULL;
    if (!pick_complex(seq, &left, &phi)) {
        return nmms_axiom_check(a, cb, seq);
    }
    nmms_arena_mark_t mark = nmms_arena_mark(a);
    nmms_sequent_t prems[3];
    rule_spec_t spec = {left, false, phi};
    int n = build_premises(a, seq, spec, prems);
    if (n <= 0) {
        nmms_arena_reset(a, mark);
        return false;
    }
    for (int i = 0; i < n; i++) {
        if (!fast_prove_rec(a, cb, &prems[i], trace)) {
            if (trace != NULL && trace->len < trace->cap) {
                trace->items[trace->len++] = (nmms_step_t){left, phi, (size_t)i};
            }
            nmms_arena_reset(a, mark);
            return false;
        }
    }
    nmms_arena_reset(a, mark);
    return true;
}

static bool refute_verify(nmms_arena_t *a, const nmms_compiled_base_t *cb,
                          const nmms_sequent_t *seq, const step_trace_t *trace) {
    nmms_arena_mark_t mark = nmms_arena_mark(a);
    nmms_sequent_t cur = *seq;
    for (size_t i = 0; i < trace->len; i++) {
        const nmms_step_t *s = &trace->items[i];
        const nmms_formula_t *const *side = s->left ? cur.ant : cur.con;
        size_t slen = s->left ? cur.ant_len : cur.con_len;
        if (!nmms_formula_in(s->phi, side, slen) || s->phi->kind == NMMS_ATOM) {
            nmms_arena_reset(a, mark);
            return false;
        }
        nmms_sequent_t prems[3];
        rule_spec_t spec = {s->left, false, s->phi};
        int n = build_premises(a, &cur, spec, prems);
        if (n <= 0 || s->idx >= (size_t)n) {
            nmms_arena_reset(a, mark);
            return false;
        }
        cur = prems[s->idx];
    }
    bool ok = nmms_all_atomic(cur.ant, cur.ant_len) && nmms_all_atomic(cur.con, cur.con_len)
              && !nmms_axiom_check(a, cb, &cur);
    nmms_arena_reset(a, mark);
    return ok;
}

bool nmms_fast_prove(nmms_arena_t *a, const nmms_compiled_base_t *cb, const nmms_sequent_t *seq) {
    return fast_prove_rec(a, cb, seq, NULL);
}

int nmms_prove_and_refute(nmms_arena_t *a, const nmms_compiled_base_t *cb,
                          const nmms_sequent_t *seq, nmms_eval_out_t *out) {
    size_t cap = seq_measure(seq);
    step_trace_t trace = {NULL, 0u, cap};
    if (cap > 0u) {
        trace.items = (nmms_step_t *)nmms_arena_alloc(a, cap * sizeof(nmms_step_t));
        if (trace.items == NULL) {
            return -1;
        }
    }
    bool derivable = fast_prove_rec(a, cb, seq, &trace);
    if (a->oom) {
        return -1;
    }
    out->derivable = derivable;
    if (derivable) {
        out->refute_ok = false;
        out->refute_len = 0u;
        return 0;
    }
    for (size_t i = 0; i < trace.len / 2u; i++) {
        nmms_step_t tmp = trace.items[i];
        trace.items[i] = trace.items[trace.len - 1u - i];
        trace.items[trace.len - 1u - i] = tmp;
    }
    out->refute_ok = refute_verify(a, cb, seq, &trace);
    out->refute_len = trace.len;
    return a->oom ? -1 : 0;
}

bool nmms_check_cert(nmms_arena_t *a, const nmms_compiled_base_t *cb,
                     const nmms_cert_t *cert, const nmms_sequent_t *seq) {
    if (cert->is_ax) {
        return nmms_axiom_check(a, cb, seq);
    }
    const nmms_formula_t *const *side = cert->left ? seq->ant : seq->con;
    size_t slen = cert->left ? seq->ant_len : seq->con_len;
    if (!nmms_formula_in(cert->principal, side, slen) || cert->principal->kind == NMMS_ATOM) {
        return false;
    }
    nmms_arena_mark_t mark = nmms_arena_mark(a);
    nmms_sequent_t prems[3];
    rule_spec_t spec = {cert->left, cert->keep, cert->principal};
    int n = build_premises(a, seq, spec, prems);
    if (n <= 0) {
        nmms_arena_reset(a, mark);
        return false;
    }
    bool ok = true;
    for (int i = 0; i < n; i++) {
        if (!nmms_check_cert(a, cb, cert->c[i], &prems[i])) {
            ok = false;
            break;
        }
    }
    nmms_arena_reset(a, mark);
    return ok;
}

/* --------------------------------------------------------------------------
 * Possibilistic cut & degree? (LeanNmms/Possibilistic.lean)
 * -------------------------------------------------------------------------- */

static int derivable_at_cut(nmms_arena_t *a, const nmms_base_t *base,
                            const nmms_q01_t *weights, const nmms_q01_t *t,
                            const nmms_sequent_t *seq) {
    nmms_arena_mark_t mark = nmms_arena_mark(a);
    nmms_entry_t *cut_e = NULL;
    size_t cut_len = 0;
    if (base->len > 0u) {
        cut_e = (nmms_entry_t *)nmms_arena_alloc(a, base->len * sizeof(nmms_entry_t));
        if (cut_e == NULL) {
            return -1;
        }
        for (size_t i = 0; i < base->len; i++) {
            if (nmms_q01_le(t, &weights[i])) {
                cut_e[cut_len++] = base->entries[i];
            }
        }
    }
    nmms_base_t cut_base = {cut_e, cut_len};
    nmms_compiled_base_t cb;
    if (nmms_compile_base(a, &cut_base, &cb) != 0) {
        nmms_arena_reset(a, mark);
        return -1;
    }
    bool ok = nmms_fast_prove(a, &cb, seq);
    int rc = a->oom ? -1 : (ok ? 1 : 0);
    nmms_arena_reset(a, mark);
    return rc;
}

int nmms_compute_degree(nmms_arena_t *a, const nmms_base_t *base, const nmms_q01_t *weights,
                        const nmms_sequent_t *seq, nmms_q01_t *out_deg) {
    nmms_q01_t zero = nmms_q01_zero();
    int zrc = derivable_at_cut(a, base, weights, &zero, seq);
    if (zrc <= 0) {
        return zrc;
    }
    bool has_best = false;
    nmms_q01_t best = zero;
    for (size_t i = base->len; i > 0u; i--) {
        const nmms_q01_t *cand = &weights[i - 1u];
        if (has_best && nmms_q01_le(cand, &best)) {
            continue;
        }
        int rc = derivable_at_cut(a, base, weights, cand, seq);
        if (rc < 0) {
            return -1;
        }
        if (rc == 1) {
            best = *cand;
            has_best = true;
        }
    }
    *out_deg = has_best ? best : zero;
    return 1;
}

/* --------------------------------------------------------------------------
 * Closure derivation & refutation checking (LeanNmms/Derivation.lean)
 * -------------------------------------------------------------------------- */

static int run_deriv_steps(nmms_arena_t *a, const nmms_closure_req_t *req,
                           const nmms_formula_t ***avail_out, size_t *avail_len_out,
                           char *reason_out) {
    nmms_compiled_base_t cb;
    if (nmms_compile_base(a, req->base, &cb) != 0) {
        snprintf(reason_out, NMMS_ERR_CAP, "out of memory");
        return -1;
    }
    size_t cap = req->init_len + req->step_len;
    const nmms_formula_t **avail = (const nmms_formula_t **)nmms_arena_alloc(
        a, (cap > 0u ? cap : 1u) * sizeof(const nmms_formula_t *));
    if (avail == NULL) {
        snprintf(reason_out, NMMS_ERR_CAP, "out of memory");
        return -1;
    }
    for (size_t i = 0; i < req->init_len; i++) {
        avail[i] = req->initial[i];
    }
    size_t avail_len = req->init_len;
    for (size_t k = 0; k < req->step_len; k++) {
        const nmms_deriv_step_t *st = &req->steps[k];
        for (size_t j = 0; j < st->prem_len; j++) {
            if (!nmms_formula_in(st->premises[j], avail, avail_len)) {
                snprintf(reason_out, NMMS_ERR_CAP,
                         "step %zu: premise is neither an initial premise nor concluded "
                         "by an earlier step", k);
                return -1;
            }
        }
        const nmms_formula_t *con_one[1] = {st->conclusion};
        nmms_sequent_t step_seq = {st->premises, st->prem_len, con_one, 1u};
        if (!nmms_check_cert(a, &cb, st->cert, &step_seq)) {
            snprintf(reason_out, NMMS_ERR_CAP,
                     "step %zu: its local proof does not check "
                     "(premises => conclusion is not shown derivable)", k);
            return -1;
        }
        avail[avail_len++] = st->conclusion;
    }
    *avail_out = avail;
    *avail_len_out = avail_len;
    return 0;
}

bool nmms_check_derivation(nmms_arena_t *a, const nmms_closure_req_t *req, char *reason_out) {
    const nmms_formula_t **avail = NULL;
    size_t avail_len = 0;
    if (run_deriv_steps(a, req, &avail, &avail_len, reason_out) != 0) {
        return false;
    }
    if (nmms_formula_in(req->claim, avail, avail_len)) {
        return true;
    }
    snprintf(reason_out, NMMS_ERR_CAP, "the steps check but never conclude the claim");
    return false;
}

bool nmms_check_closure_refutation(nmms_arena_t *a, const nmms_closure_req_t *req,
                                   char *reason_out) {
    if (req->claim->kind != NMMS_ATOM) {
        snprintf(reason_out, NMMS_ERR_CAP, "closure refutations need an atomic claim");
        return false;
    }
    if (!nmms_all_atomic(req->initial, req->init_len)) {
        snprintf(reason_out, NMMS_ERR_CAP,
                 "closure refutations need atomic initial premises");
        return false;
    }
    for (size_t i = 0; i < req->init_len; i++) {
        if (!nmms_str_in(req->initial[i]->atom, req->closure, req->cl_len)) {
            snprintf(reason_out, NMMS_ERR_CAP,
                     "the listed closure leaves out an initial premise");
            return false;
        }
    }
    if (nmms_str_in(req->claim->atom, req->closure, req->cl_len)) {
        snprintf(reason_out, NMMS_ERR_CAP, "the listed closure contains the claim");
        return false;
    }
    for (size_t i = 0; i < req->base->len; i++) {
        if (nmms_entry_fires_on(&req->base->entries[i], req->closure, req->cl_len)) {
            snprintf(reason_out, NMMS_ERR_CAP,
                     "not saturated: a base entry licenses a conclusion outside the listed closure");
            return false;
        }
    }
    const nmms_formula_t **avail = NULL;
    size_t avail_len = 0;
    if (run_deriv_steps(a, req, &avail, &avail_len, reason_out) != 0) {
        return false;
    }
    for (size_t i = 0; i < req->cl_len; i++) {
        nmms_formula_t atom_f = {NMMS_ATOM, req->closure[i], NULL, NULL};
        if (!nmms_formula_in(&atom_f, avail, avail_len)) {
            snprintf(reason_out, NMMS_ERR_CAP, "the steps never reach a listed atom");
            return false;
        }
    }
    return true;
}
