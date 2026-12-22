/*
 * nmms_core.c — Iterative O(1)-stack fastProve + findRefute, in-place refute
 *               verification, and possibilistic cut / degree?.
 */

#include "nmms_internal.h"
#include <stdlib.h>
#include <string.h>

/* --------------------------------------------------------------------------
 * Iterative O(1)-stack worklist helpers (reverse-order vectors for O(1) cons)
 * -------------------------------------------------------------------------- */

typedef struct {
    const nmms_formula_t **items;
    size_t len;
    size_t cap;
} fvec_t;

typedef struct {
    bool left;
    const nmms_formula_t *phi;
    uint8_t next_idx;
    size_t trace_len;
    nmms_arena_mark_t arena_mark;
    const nmms_formula_t **snap_ant;
    size_t snap_ant_len;
    const nmms_formula_t **snap_con;
    size_t snap_con_len;
} branch_frame_t;

typedef struct {
    branch_frame_t *items;
    size_t len;
    size_t cap;
} frame_vec_t;

typedef struct {
    nmms_step_t *items;
    size_t len;
    size_t cap;
} step_vec_t;

static void *checked_grow(void *ptr, size_t *cap, size_t need, size_t elem_size) {
    if (need <= *cap) {
        return ptr;
    }
    size_t ncap = (*cap == 0u) ? 32u : *cap;
    while (ncap < need) {
        if (ncap > SIZE_MAX / 2u) {
            ncap = need;
            break;
        }
        ncap *= 2u;
    }
    if (elem_size != 0u && ncap > SIZE_MAX / elem_size) {
        return NULL;
    }
    void *nd = realloc(ptr, ncap * elem_size);
    if (nd == NULL) {
        return NULL;
    }
    *cap = ncap;
    return nd;
}

static int fvec_push(fvec_t *v, const nmms_formula_t *f) {
    if (v->len == SIZE_MAX) {
        return -1;
    }
    if (v->len + 1u > v->cap) {
        void *nd = checked_grow(v->items, &v->cap, v->len + 1u, sizeof(const nmms_formula_t *));
        if (nd == NULL) {
            return -1;
        }
        v->items = (const nmms_formula_t **)nd;
    }
    v->items[v->len++] = f;
    return 0;
}

static int fvec_load_rev(fvec_t *v, const nmms_formula_t *const *src, size_t len) {
    if (len > v->cap) {
        void *nd = checked_grow(v->items, &v->cap, len, sizeof(const nmms_formula_t *));
        if (nd == NULL) {
            return -1;
        }
        v->items = (const nmms_formula_t **)nd;
    }
    for (size_t i = 0; i < len; i++) {
        v->items[i] = src[len - 1u - i];
    }
    v->len = len;
    return 0;
}

static int fvec_copy(fvec_t *v, const nmms_formula_t *const *src, size_t len) {
    if (len > v->cap) {
        void *nd = checked_grow(v->items, &v->cap, len, sizeof(const nmms_formula_t *));
        if (nd == NULL) {
            return -1;
        }
        v->items = (const nmms_formula_t **)nd;
    }
    if (len > 0u) {
        memcpy(v->items, src, len * sizeof(const nmms_formula_t *));
    }
    v->len = len;
    return 0;
}

static void fvec_remove_eq(fvec_t *v, const nmms_formula_t *phi) {
    size_t w = 0;
    for (size_t i = 0; i < v->len; i++) {
        if (!nmms_formula_eq(v->items[i], phi)) {
            v->items[w++] = v->items[i];
        }
    }
    v->len = w;
}

static int step_vec_push(step_vec_t *v, nmms_step_t st) {
    if (v->len == SIZE_MAX) {
        return -1;
    }
    if (v->len + 1u > v->cap) {
        void *nd = checked_grow(v->items, &v->cap, v->len + 1u, sizeof(nmms_step_t));
        if (nd == NULL) {
            return -1;
        }
        v->items = (nmms_step_t *)nd;
    }
    v->items[v->len++] = st;
    return 0;
}

static int frame_vec_push(frame_vec_t *v, const branch_frame_t *fr) {
    if (v->len == SIZE_MAX) {
        return -1;
    }
    if (v->len + 1u > v->cap) {
        void *nd = checked_grow(v->items, &v->cap, v->len + 1u, sizeof(branch_frame_t));
        if (nd == NULL) {
            return -1;
        }
        v->items = (branch_frame_t *)nd;
    }
    v->items[v->len++] = *fr;
    return 0;
}

static int rule_arity_core(bool left, nmms_formula_kind_t k) {
    if (k == NMMS_NEG) {
        return 1;
    }
    if (k == NMMS_CONJ) {
        return left ? 1 : 3;
    }
    if (k == NMMS_DISJ || k == NMMS_IMPL) {
        return left ? 3 : 1;
    }
    return 0;
}

static int apply_branch_add(fvec_t *ant, fvec_t *con, bool left,
                            const nmms_formula_t *phi, uint8_t idx) {
    if (left) {
        if (phi->kind == NMMS_NEG) {
            return fvec_push(con, phi->left);
        }
        if (phi->kind == NMMS_CONJ) {
            return (fvec_push(ant, phi->right) == 0 && fvec_push(ant, phi->left) == 0) ? 0 : -1;
        }
        if (phi->kind == NMMS_DISJ) {
            if (idx == 0u) {
                return fvec_push(ant, phi->left);
            }
            if (idx == 1u) {
                return fvec_push(ant, phi->right);
            }
            return (fvec_push(ant, phi->right) == 0 && fvec_push(ant, phi->left) == 0) ? 0 : -1;
        }
        if (idx == 0u) {
            return fvec_push(con, phi->left);
        }
        if (idx == 1u) {
            return fvec_push(ant, phi->right);
        }
        return (fvec_push(ant, phi->right) == 0 && fvec_push(con, phi->left) == 0) ? 0 : -1;
    }
    if (phi->kind == NMMS_NEG) {
        return fvec_push(ant, phi->left);
    }
    if (phi->kind == NMMS_IMPL) {
        return (fvec_push(ant, phi->left) == 0 && fvec_push(con, phi->right) == 0) ? 0 : -1;
    }
    if (phi->kind == NMMS_DISJ) {
        return (fvec_push(con, phi->right) == 0 && fvec_push(con, phi->left) == 0) ? 0 : -1;
    }
    if (idx == 0u) {
        return fvec_push(con, phi->left);
    }
    if (idx == 1u) {
        return fvec_push(con, phi->right);
    }
    return (fvec_push(con, phi->right) == 0 && fvec_push(con, phi->left) == 0) ? 0 : -1;
}

static bool pick_complex_rev(nmms_arena_t *a, const fvec_t *ant, const fvec_t *con,
                             bool *left_out, const nmms_formula_t **phi_out) {
    uint64_t scanned = 0;
    for (size_t i = ant->len; i > 0u; i--) {
        scanned++;
        if (ant->items[i - 1u]->kind != NMMS_ATOM) {
            nmms_arena_charge(a, scanned);
            *left_out = true;
            *phi_out = ant->items[i - 1u];
            return true;
        }
    }
    for (size_t i = con->len; i > 0u; i--) {
        scanned++;
        if (con->items[i - 1u]->kind != NMMS_ATOM) {
            nmms_arena_charge(a, scanned);
            *left_out = false;
            *phi_out = con->items[i - 1u];
            return true;
        }
    }
    nmms_arena_charge(a, scanned + 1u);
    return false;
}

typedef struct {
    nmms_arena_t *a;
    const nmms_compiled_base_t *cb;
    fvec_t ant;
    fvec_t con;
    frame_vec_t frames;
    step_vec_t *trace;
} prove_state_t;

static int push_branch_frame(prove_state_t *st, bool left, const nmms_formula_t *phi) {
    branch_frame_t fr;
    memset(&fr, 0, sizeof(fr));
    fr.left = left;
    fr.phi = phi;
    fr.next_idx = 1u;
    fr.trace_len = (st->trace != NULL) ? st->trace->len : 0u;
    fr.arena_mark = nmms_arena_mark(st->a);
    fr.snap_ant_len = st->ant.len;
    fr.snap_con_len = st->con.len;
    if (st->ant.len > 0u) {
        fr.snap_ant = (const nmms_formula_t **)nmms_arena_calloc(
            st->a, st->ant.len, sizeof(const nmms_formula_t *));
        if (fr.snap_ant == NULL) {
            nmms_arena_reset(st->a, fr.arena_mark);
            return NMMS_ERR_OOM;
        }
        memcpy(fr.snap_ant, st->ant.items, st->ant.len * sizeof(const nmms_formula_t *));
    }
    if (st->con.len > 0u) {
        fr.snap_con = (const nmms_formula_t **)nmms_arena_calloc(
            st->a, st->con.len, sizeof(const nmms_formula_t *));
        if (fr.snap_con == NULL) {
            nmms_arena_reset(st->a, fr.arena_mark);
            return NMMS_ERR_OOM;
        }
        memcpy(fr.snap_con, st->con.items, st->con.len * sizeof(const nmms_formula_t *));
    }
    if (frame_vec_push(&st->frames, &fr) != 0) {
        st->a->oom = 1;
        nmms_arena_reset(st->a, fr.arena_mark);
        return NMMS_ERR_OOM;
    }
    return 0;
}

static int advance_branch(prove_state_t *st) {
    branch_frame_t *fr = &st->frames.items[st->frames.len - 1u];
    if (!nmms_arena_charge(st->a, 1u + (uint64_t)fr->snap_ant_len + (uint64_t)fr->snap_con_len)) {
        return NMMS_ERR_LIMIT;
    }
    if (fvec_copy(&st->ant, fr->snap_ant, fr->snap_ant_len) != 0
        || fvec_copy(&st->con, fr->snap_con, fr->snap_con_len) != 0) {
        st->a->oom = 1;
        return NMMS_ERR_OOM;
    }
    uint8_t idx = fr->next_idx;
    bool left = fr->left;
    const nmms_formula_t *phi = fr->phi;
    if (st->trace != NULL) {
        st->trace->len = fr->trace_len;
        if (step_vec_push(st->trace, (nmms_step_t){left, phi, idx}) != 0) {
            st->a->oom = 1;
            return NMMS_ERR_OOM;
        }
    }
    if (idx == 1u) {
        fr->next_idx = 2u;
    } else {
        nmms_arena_mark_t m = fr->arena_mark;
        st->frames.len--;
        nmms_arena_reset(st->a, m);
    }
    if (apply_branch_add(&st->ant, &st->con, left, phi, idx) != 0) {
        st->a->oom = 1;
        return NMMS_ERR_OOM;
    }
    return 0;
}

/* Handle atomic leaf: returns 2 to continue search, or final rc (1, 0, NMMS_ERR_*). */
static int handle_leaf(prove_state_t *st) {
    nmms_sequent_t leaf = {st->ant.items, st->ant.len, st->con.items, st->con.len};
    bool ok = nmms_axiom_check(st->a, st->cb, &leaf);
    if (st->a->limit_hit) {
        return NMMS_ERR_LIMIT;
    }
    if (st->a->oom) {
        return NMMS_ERR_OOM;
    }
    if (!ok) {
        return 0;
    }
    if (st->frames.len == 0u) {
        return 1;
    }
    int arc = advance_branch(st);
    return (arc == 0) ? 2 : arc;
}

static int step_complex(prove_state_t *st, bool left, const nmms_formula_t *phi) {
    fvec_t *side = left ? &st->ant : &st->con;
    if (!nmms_arena_charge(st->a, 1u + (uint64_t)side->len)) {
        return NMMS_ERR_LIMIT;
    }
    int ar = rule_arity_core(left, phi->kind);
    fvec_remove_eq(side, phi);
    if (ar == 3) {
        int prc = push_branch_frame(st, left, phi);
        if (prc != 0) {
            return prc;
        }
    }
    if ((st->trace != NULL && step_vec_push(st->trace, (nmms_step_t){left, phi, 0u}) != 0)
        || apply_branch_add(&st->ant, &st->con, left, phi, 0u) != 0) {
        st->a->oom = 1;
        return NMMS_ERR_OOM;
    }
    return 0;
}

/* Returns 1 derivable, 0 underivable (trace populated), NMMS_ERR_OOM, or NMMS_ERR_LIMIT. */
static int prove_iter(nmms_arena_t *a, const nmms_compiled_base_t *cb,
                      const nmms_sequent_t *seq, step_vec_t *trace) {
    nmms_arena_mark_t root_mark = nmms_arena_mark(a);
    prove_state_t st;
    memset(&st, 0, sizeof(st));
    st.a = a;
    st.cb = cb;
    st.trace = trace;
    int rc = NMMS_ERR_OOM;
    if (fvec_load_rev(&st.ant, seq->ant, seq->ant_len) != 0
        || fvec_load_rev(&st.con, seq->con, seq->con_len) != 0) {
        a->oom = 1;
        goto done;
    }
    for (;;) {
        if (!nmms_arena_step(a)) {
            rc = NMMS_ERR_LIMIT;
            break;
        }
        bool left = false;
        const nmms_formula_t *phi = NULL;
        bool has_cx = pick_complex_rev(a, &st.ant, &st.con, &left, &phi);
        if (a->limit_hit) {
            rc = NMMS_ERR_LIMIT;
            break;
        }
        if (!has_cx) {
            int lrc = handle_leaf(&st);
            if (lrc == 2) {
                continue;
            }
            rc = lrc;
            break;
        }
        int src = step_complex(&st, left, phi);
        if (src != 0) {
            rc = src;
            break;
        }
    }
done:
    free(st.ant.items);
    free(st.con.items);
    free(st.frames.items);
    nmms_arena_reset(a, root_mark);
    return rc;
}

static bool formula_in_rev(nmms_arena_t *a, const nmms_formula_t *phi, const fvec_t *v) {
    for (size_t i = v->len; i > 0u; i--) {
        if (!nmms_arena_charge(a, 1u)) {
            return false;
        }
        if (nmms_formula_eq(phi, v->items[i - 1u])) {
            return true;
        }
    }
    return false;
}

static int refute_verify(nmms_arena_t *a, const nmms_compiled_base_t *cb,
                         const nmms_sequent_t *seq, const step_vec_t *trace) {
    fvec_t ant = {NULL, 0u, 0u};
    fvec_t con = {NULL, 0u, 0u};
    int rc = 0;
    if (fvec_load_rev(&ant, seq->ant, seq->ant_len) != 0
        || fvec_load_rev(&con, seq->con, seq->con_len) != 0) {
        a->oom = 1;
        rc = NMMS_ERR_OOM;
        goto done;
    }
    for (size_t i = 0; i < trace->len; i++) {
        const nmms_step_t *s = &trace->items[i];
        fvec_t *side = s->left ? &ant : &con;
        int ar = rule_arity_core(s->left, s->phi->kind);
        bool in_side = (ar > 0 && s->idx < (size_t)ar) && formula_in_rev(a, s->phi, side);
        if (a->limit_hit || !nmms_arena_charge(a, 1u + (uint64_t)side->len)) {
            rc = NMMS_ERR_LIMIT;
            goto done;
        }
        if (!in_side) {
            rc = 0;
            goto done;
        }
        fvec_remove_eq(side, s->phi);
        if (apply_branch_add(&ant, &con, s->left, s->phi, (uint8_t)s->idx) != 0) {
            a->oom = 1;
            rc = NMMS_ERR_OOM;
            goto done;
        }
    }
    nmms_sequent_t leaf = {ant.items, ant.len, con.items, con.len};
    bool ok = nmms_all_atomic(leaf.ant, leaf.ant_len)
              && nmms_all_atomic(leaf.con, leaf.con_len)
              && !nmms_axiom_check(a, cb, &leaf);
    rc = a->limit_hit ? NMMS_ERR_LIMIT : (a->oom ? NMMS_ERR_OOM : (ok ? 1 : 0));
done:
    free(ant.items);
    free(con.items);
    return rc;
}

int nmms_fast_prove(nmms_arena_t *a, const nmms_compiled_base_t *cb, const nmms_sequent_t *seq) {
    return prove_iter(a, cb, seq, NULL);
}

int nmms_prove_and_refute(nmms_arena_t *a, const nmms_compiled_base_t *cb,
                          const nmms_sequent_t *seq, nmms_eval_out_t *out) {
    step_vec_t trace = {NULL, 0u, 0u};
    int prc = prove_iter(a, cb, seq, &trace);
    if (prc < 0) {
        free(trace.items);
        return prc;
    }
    out->derivable = (prc == 1);
    if (out->derivable) {
        free(trace.items);
        out->refute_ok = false;
        out->refute_len = 0u;
        return 0;
    }
    int rrc = refute_verify(a, cb, seq, &trace);
    size_t rlen = trace.len;
    free(trace.items);
    if (rrc < 0) {
        return rrc;
    }
    out->refute_ok = (rrc == 1);
    out->refute_len = rlen;
    return 0;
}

/* --------------------------------------------------------------------------
 * Possibilistic cut & degree? (LeanNmms/Possibilistic.lean)
 * -------------------------------------------------------------------------- */

static int derivable_at_cut(nmms_arena_t *a, const nmms_base_t *base,
                            const nmms_q01_t *weights, const nmms_q01_t *t,
                            const nmms_sequent_t *seq) {
    if (!nmms_arena_charge(a, 1u + (uint64_t)base->len)) {
        return NMMS_ERR_LIMIT;
    }
    nmms_arena_mark_t mark = nmms_arena_mark(a);
    nmms_entry_t *cut_e = NULL;
    size_t cut_len = 0;
    if (base->len > 0u) {
        cut_e = (nmms_entry_t *)nmms_arena_calloc(a, base->len, sizeof(nmms_entry_t));
        if (cut_e == NULL) {
            return NMMS_ERR_OOM;
        }
        for (size_t i = 0; i < base->len; i++) {
            if (nmms_q01_le(t, &weights[i])) {
                cut_e[cut_len++] = base->entries[i];
            }
        }
    }
    nmms_base_t cut_base = {cut_e, cut_len};
    nmms_compiled_base_t cb;
    int crc = nmms_compile_base(a, &cut_base, &cb);
    if (crc != 0) {
        nmms_arena_reset(a, mark);
        return crc;
    }
    int rc = nmms_fast_prove(a, &cb, seq);
    nmms_arena_reset(a, mark);
    return a->limit_hit ? NMMS_ERR_LIMIT : (a->oom ? NMMS_ERR_OOM : rc);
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
            return rc;
        }
        if (rc == 1) {
            best = *cand;
            has_best = true;
        }
    }
    *out_deg = has_best ? best : zero;
    return 1;
}
