/*
 * nmms.h — In-process C99 Non-Monotonic Multi-Conclusion Sequent Calculus (NMMS)
 *
 * Differentially tested against the verified Lean 4 specification (LeanNmms modules and Main.lean):
 *   - No hidden Containment axiom (axioms are atomic base sequents only)
 *   - Exact / Monotone / Guarded (antecedent, consequent, exclusion pairs) bases
 *   - Non-backtracking invertible proof search, one-branch refutation & checker
 *   - Proof-tree certificate verification (including keep: true/false)
 *   - Possibilistic 40-digit exact rational Q01 weights, cuts, and degree?
 *   - Closure derivation and closure-refutation certificate verification
 *
 * Zero external dependencies. Strict ISO C99.
 */

#ifndef NMMS_H
#define NMMS_H

#include <stdbool.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/* --------------------------------------------------------------------------
 * JSONL-in-process C ABI (wire-compatible with nmms-lean)
 * -------------------------------------------------------------------------- */

/* Evaluate one query JSON buffer in-process.
 * Returns a NUL-terminated heap-allocated JSON string matching nmms-lean's
 * wire format, or NULL on allocation failure. Free with nmms_free(). */
char *nmms_eval_json(const char *query_json, size_t len);

/* Evaluate a newline-delimited batch of JSON queries in one call.
 * Blank lines produce no output line (matching nmms-lean). Each non-blank
 * line produces one '\n'-terminated JSON result line.
 * Returns a NUL-terminated heap-allocated buffer, or NULL on OOM.
 * Free with nmms_free(). */
char *nmms_eval_batch_jsonl(const char *jsonl, size_t len);

/* Free a string returned by nmms_eval_json() or nmms_eval_batch_jsonl(). */
void nmms_free(char *ptr);

/* Return library version string (static storage, never freed). */
const char *nmms_version(void);

/* --------------------------------------------------------------------------
 * Structured C99 API (zero JSON overhead for C / Rust / Go / Swift callers)
 * -------------------------------------------------------------------------- */

typedef struct {
    const char *data;
    size_t len;
} nmms_str_t;

typedef enum {
    NMMS_ATOM = 0,
    NMMS_NEG = 1,
    NMMS_CONJ = 2,
    NMMS_DISJ = 3,
    NMMS_IMPL = 4
} nmms_formula_kind_t;

typedef struct nmms_formula nmms_formula_t;
struct nmms_formula {
    nmms_formula_kind_t kind;
    nmms_str_t atom;
    const nmms_formula_t *left;
    const nmms_formula_t *right;
};

typedef enum {
    NMMS_ROB_EXACT = 0,
    NMMS_ROB_MONOTONE = 1,
    NMMS_ROB_GUARDED = 2
} nmms_rob_kind_t;

typedef struct {
    const nmms_str_t *ant;
    size_t ant_len;
    const nmms_str_t *con;
    size_t con_len;
} nmms_excl_pair_t;

typedef struct {
    const nmms_str_t *left;
    size_t left_len;
    const nmms_str_t *right;
    size_t right_len;
    const nmms_excl_pair_t *pairs;
    size_t pairs_len;
} nmms_guard_t;

typedef struct {
    const nmms_str_t *ant;
    size_t ant_len;
    const nmms_str_t *con;
    size_t con_len;
    nmms_rob_kind_t rob_kind;
    nmms_guard_t guard;
} nmms_entry_t;

typedef struct {
    const nmms_entry_t *entries;
    size_t len;
} nmms_base_t;

typedef struct {
    const nmms_formula_t *const *ant;
    size_t ant_len;
    const nmms_formula_t *const *con;
    size_t con_len;
} nmms_sequent_t;

typedef struct {
    bool derivable;
    bool refute_ok;
    size_t refute_len;
} nmms_eval_out_t;

/* Structured C99 API error codes (all negative; non-negative values indicate success). */
#define NMMS_ERR_INVALID (-1) /* invalid caller argument, malformed weight, or small buffer */
#define NMMS_ERR_OOM     (-2) /* out of memory or per-request arena memory limit exceeded */
#define NMMS_ERR_LIMIT   (-3) /* per-request proof step or work budget exceeded */

/* Decide sequent derivability over an unweighted material base.
 * When underivable, also builds and verifies a one-branch refutation.
 * Returns 0 on success, or a negative NMMS_ERR_* code on error. */
int nmms_decide(const nmms_base_t *base, const nmms_sequent_t *seq, nmms_eval_out_t *out);

/* Compute the possibilistic degree of a sequent over a weighted base.
 * `weights` must have `base->len` decimal rational strings ("n" or "n/d" in [0,1]).
 * Writes "n/d" (NUL-terminated) into `degree_buf` (recommended cap >= 96).
 * Returns 1 if a degree exists, 0 if no cut derives the sequent, or a negative NMMS_ERR_* code. */
int nmms_decide_weighted_degree(const nmms_base_t *base, const char *const *weights,
                                const nmms_sequent_t *seq, char *degree_buf, size_t buf_cap);

#ifdef __cplusplus
}
#endif

#endif /* NMMS_H */
