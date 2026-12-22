/*
 * nmms_base.c — Formula/set equality, material base matching (LeanNmms/Base.lean),
 *               and 64-bit bitmask compiled base fast path.
 */

#include "nmms_internal.h"
#include <string.h>

#define NMMS_EXTRA_ATOM_BIT (1ULL << 63)

bool nmms_str_eq(nmms_str_t a, nmms_str_t b) {
    return a.len == b.len && (a.len == 0u || memcmp(a.data, b.data, a.len) == 0);
}

bool nmms_str_in(nmms_str_t needle, const nmms_str_t *hay, size_t len) {
    for (size_t i = 0; i < len; i++) {
        if (nmms_str_eq(needle, hay[i])) {
            return true;
        }
    }
    return false;
}

bool nmms_str_subset(const nmms_str_t *x, size_t xlen, const nmms_str_t *y, size_t ylen) {
    for (size_t i = 0; i < xlen; i++) {
        if (!nmms_str_in(x[i], y, ylen)) {
            return false;
        }
    }
    return true;
}

bool nmms_str_set_eq(const nmms_str_t *x, size_t xlen, const nmms_str_t *y, size_t ylen) {
    return nmms_str_subset(x, xlen, y, ylen) && nmms_str_subset(y, ylen, x, xlen);
}

bool nmms_formula_eq(const nmms_formula_t *a, const nmms_formula_t *b) {
    if (a == b) {
        return true;
    }
    if (a->kind != b->kind) {
        return false;
    }
    if (a->kind == NMMS_ATOM) {
        return nmms_str_eq(a->atom, b->atom);
    }
    if (a->kind == NMMS_NEG) {
        return nmms_formula_eq(a->left, b->left);
    }
    return nmms_formula_eq(a->left, b->left) && nmms_formula_eq(a->right, b->right);
}

bool nmms_formula_in(const nmms_formula_t *phi, const nmms_formula_t *const *list, size_t len) {
    for (size_t i = 0; i < len; i++) {
        if (nmms_formula_eq(phi, list[i])) {
            return true;
        }
    }
    return false;
}

bool nmms_all_atomic(const nmms_formula_t *const *fs, size_t len) {
    for (size_t i = 0; i < len; i++) {
        if (fs[i]->kind != NMMS_ATOM) {
            return false;
        }
    }
    return true;
}

static bool guard_allows_str(const nmms_guard_t *g, const nmms_str_t *ga, size_t ga_len,
                             const nmms_str_t *da, size_t da_len) {
    for (size_t i = 0; i < g->left_len; i++) {
        if (nmms_str_in(g->left[i], ga, ga_len)) {
            return false;
        }
    }
    for (size_t i = 0; i < g->right_len; i++) {
        if (nmms_str_in(g->right[i], da, da_len)) {
            return false;
        }
    }
    for (size_t i = 0; i < g->pairs_len; i++) {
        const nmms_excl_pair_t *p = &g->pairs[i];
        if (nmms_str_subset(p->ant, p->ant_len, ga, ga_len)
            && nmms_str_subset(p->con, p->con_len, da, da_len)) {
            return false;
        }
    }
    return true;
}

bool nmms_entry_matches(const nmms_entry_t *e, const nmms_str_t *ga, size_t ga_len,
                        const nmms_str_t *da, size_t da_len) {
    if (e->rob_kind == NMMS_ROB_EXACT) {
        return nmms_str_set_eq(e->ant, e->ant_len, ga, ga_len)
               && nmms_str_set_eq(e->con, e->con_len, da, da_len);
    }
    if (!nmms_str_subset(e->ant, e->ant_len, ga, ga_len)
        || !nmms_str_subset(e->con, e->con_len, da, da_len)) {
        return false;
    }
    if (e->rob_kind == NMMS_ROB_MONOTONE) {
        return true;
    }
    return guard_allows_str(&e->guard, ga, ga_len, da, da_len);
}

bool nmms_entry_fires_on(const nmms_entry_t *e, const nmms_str_t *cl, size_t cl_len) {
    if (!nmms_str_subset(e->ant, e->ant_len, cl, cl_len)) {
        return false;
    }
    for (size_t i = 0; i < e->con_len; i++) {
        if (nmms_str_in(e->con[i], cl, cl_len)) {
            return false;
        }
    }
    if (e->rob_kind == NMMS_ROB_GUARDED) {
        return guard_allows_str(&e->guard, e->ant, e->ant_len, e->con, e->con_len);
    }
    return true;
}

static int intern_atom(nmms_str_t *pool, size_t *count, nmms_str_t atom) {
    for (size_t i = 0; i < *count; i++) {
        if (nmms_str_eq(pool[i], atom)) {
            return (int)i;
        }
    }
    if (*count >= 63u) {
        return -1;
    }
    pool[*count] = atom;
    return (int)((*count)++);
}

static int intern_list_mask(nmms_str_t *pool, size_t *count, const nmms_str_t *xs,
                            size_t len, uint64_t *mask_out) {
    uint64_t m = 0;
    for (size_t i = 0; i < len; i++) {
        int id = intern_atom(pool, count, xs[i]);
        if (id < 0) {
            return -1;
        }
        m |= (1ULL << (unsigned)id);
    }
    *mask_out = m;
    return 0;
}

static int compile_one_entry(nmms_arena_t *a, nmms_str_t *pool, size_t *count,
                             const nmms_entry_t *e, nmms_fast_entry_t *fe) {
    memset(fe, 0, sizeof(*fe));
    fe->rob_kind = e->rob_kind;
    if (intern_list_mask(pool, count, e->ant, e->ant_len, &fe->ant_mask) != 0
        || intern_list_mask(pool, count, e->con, e->con_len, &fe->con_mask) != 0) {
        return -1;
    }
    if (e->rob_kind != NMMS_ROB_GUARDED) {
        return 0;
    }
    if (intern_list_mask(pool, count, e->guard.left, e->guard.left_len, &fe->left_mask) != 0
        || intern_list_mask(pool, count, e->guard.right, e->guard.right_len, &fe->right_mask) != 0) {
        return -1;
    }
    fe->pairs_len = e->guard.pairs_len;
    if (fe->pairs_len == 0u) {
        return 0;
    }
    fe->pair_ant = (uint64_t *)nmms_arena_alloc(a, fe->pairs_len * sizeof(uint64_t));
    fe->pair_con = (uint64_t *)nmms_arena_alloc(a, fe->pairs_len * sizeof(uint64_t));
    if (fe->pair_ant == NULL || fe->pair_con == NULL) {
        return -2;
    }
    for (size_t j = 0; j < fe->pairs_len; j++) {
        if (intern_list_mask(pool, count, e->guard.pairs[j].ant, e->guard.pairs[j].ant_len,
                             &fe->pair_ant[j]) != 0
            || intern_list_mask(pool, count, e->guard.pairs[j].con, e->guard.pairs[j].con_len,
                                &fe->pair_con[j]) != 0) {
            return -1;
        }
    }
    return 0;
}

int nmms_compile_base(nmms_arena_t *a, const nmms_base_t *base, nmms_compiled_base_t *out) {
    memset(out, 0, sizeof(*out));
    out->raw = base;
    if (base->len == 0u) {
        out->use_mask = true;
        return 0;
    }
    nmms_str_t *pool = (nmms_str_t *)nmms_arena_alloc(a, 63u * sizeof(nmms_str_t));
    nmms_fast_entry_t *fast = (nmms_fast_entry_t *)nmms_arena_alloc(
        a, base->len * sizeof(nmms_fast_entry_t));
    if (pool == NULL || fast == NULL) {
        return -1;
    }
    size_t count = 0;
    for (size_t i = 0; i < base->len; i++) {
        int rc = compile_one_entry(a, pool, &count, &base->entries[i], &fast[i]);
        if (rc == -2) {
            return -1;
        }
        if (rc == -1) {
            out->use_mask = false;
            return 0;
        }
    }
    out->use_mask = true;
    out->atoms = pool;
    out->atom_count = count;
    out->fast = fast;
    return 0;
}

static uint64_t side_atom_mask(const nmms_compiled_base_t *cb,
                               const nmms_formula_t *const *fs, size_t len) {
    uint64_t m = 0;
    for (size_t i = 0; i < len; i++) {
        nmms_str_t name = fs[i]->atom;
        bool found = false;
        for (size_t j = 0; j < cb->atom_count; j++) {
            if (nmms_str_eq(name, cb->atoms[j])) {
                m |= (1ULL << (unsigned)j);
                found = true;
                break;
            }
        }
        if (!found) {
            m |= NMMS_EXTRA_ATOM_BIT;
        }
    }
    return m;
}

static bool fast_entry_matches(const nmms_fast_entry_t *fe, uint64_t ga, uint64_t da) {
    if (fe->rob_kind == NMMS_ROB_EXACT) {
        return fe->ant_mask == ga && fe->con_mask == da;
    }
    if ((fe->ant_mask & ga) != fe->ant_mask || (fe->con_mask & da) != fe->con_mask) {
        return false;
    }
    if (fe->rob_kind == NMMS_ROB_MONOTONE) {
        return true;
    }
    if ((fe->left_mask & ga) != 0ULL || (fe->right_mask & da) != 0ULL) {
        return false;
    }
    for (size_t i = 0; i < fe->pairs_len; i++) {
        if ((fe->pair_ant[i] & ga) == fe->pair_ant[i]
            && (fe->pair_con[i] & da) == fe->pair_con[i]) {
            return false;
        }
    }
    return true;
}

bool nmms_axiom_check(nmms_arena_t *a, const nmms_compiled_base_t *cb,
                      const nmms_sequent_t *seq) {
    if (!nmms_all_atomic(seq->ant, seq->ant_len) || !nmms_all_atomic(seq->con, seq->con_len)) {
        return false;
    }
    if (cb->raw->len == 0u) {
        return false;
    }
    if (cb->use_mask) {
        uint64_t ga = side_atom_mask(cb, seq->ant, seq->ant_len);
        uint64_t da = side_atom_mask(cb, seq->con, seq->con_len);
        for (size_t i = 0; i < cb->raw->len; i++) {
            if (fast_entry_matches(&cb->fast[i], ga, da)) {
                return true;
            }
        }
        return false;
    }
    nmms_arena_mark_t mark = nmms_arena_mark(a);
    nmms_str_t *ga = (nmms_str_t *)nmms_arena_alloc(a, seq->ant_len * sizeof(nmms_str_t));
    nmms_str_t *da = (nmms_str_t *)nmms_arena_alloc(a, seq->con_len * sizeof(nmms_str_t));
    if (ga == NULL || da == NULL) {
        nmms_arena_reset(a, mark);
        return false;
    }
    for (size_t i = 0; i < seq->ant_len; i++) {
        ga[i] = seq->ant[i]->atom;
    }
    for (size_t i = 0; i < seq->con_len; i++) {
        da[i] = seq->con[i]->atom;
    }
    bool ok = false;
    for (size_t i = 0; i < cb->raw->len; i++) {
        if (nmms_entry_matches(&cb->raw->entries[i], ga, seq->ant_len, da, seq->con_len)) {
            ok = true;
            break;
        }
    }
    nmms_arena_reset(a, mark);
    return ok;
}
