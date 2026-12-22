/*
 * nmms_internal.h — Internal declarations shared across c/nmms_*.c modules.
 */

#ifndef NMMS_INTERNAL_H
#define NMMS_INTERNAL_H

#include "nmms.h"
#include <stdint.h>

#define NMMS_MAX_DEPTH 256u
#define NMMS_MAX_LINE_BYTES (4u * 1024u * 1024u)
#define NMMS_MAX_ARENA_BYTES (64u * 1024u * 1024u)
#define NMMS_MAX_PROOF_STEPS 2000000ULL
#define NMMS_MAX_WORK_UNITS 20000000ULL
#define NMMS_MAX_CONN 1000000u
#define NMMS_ERR_CAP 256u

/* --------------------------------------------------------------------------
 * Slab bump arena (guarantees zero leaks across every error path)
 * -------------------------------------------------------------------------- */

typedef struct nmms_slab {
    struct nmms_slab *next;
    size_t cap;
    size_t used;
    uint64_t align_pad;
} nmms_slab_t;

typedef struct {
    nmms_slab_t *head;
    size_t total_bytes;
    uint64_t work_rem;
    uint64_t steps_rem;
    int oom;
    int limit_hit;
} nmms_arena_t;

typedef struct {
    nmms_slab_t *slab;
    size_t used;
} nmms_arena_mark_t;

void nmms_arena_init(nmms_arena_t *a);
void nmms_arena_destroy(nmms_arena_t *a);
void *nmms_arena_alloc(nmms_arena_t *a, size_t size);
void *nmms_arena_calloc(nmms_arena_t *a, size_t count, size_t elem_size);
nmms_arena_mark_t nmms_arena_mark(const nmms_arena_t *a);
void nmms_arena_reset(nmms_arena_t *a, nmms_arena_mark_t mark);
bool nmms_arena_charge(nmms_arena_t *a, uint64_t cost);
bool nmms_arena_step(nmms_arena_t *a);
uint64_t nmms_fnv1a(nmms_str_t s);

/* --------------------------------------------------------------------------
 * Dynamic output buffer
 * -------------------------------------------------------------------------- */

typedef struct {
    char *data;
    size_t len;
    size_t cap;
    int oom;
} nmms_buf_t;

void nmms_buf_init(nmms_buf_t *b);
void nmms_buf_free(nmms_buf_t *b);
void nmms_buf_put(nmms_buf_t *b, const char *s, size_t n);
void nmms_buf_puts(nmms_buf_t *b, const char *s);
void nmms_buf_putc(nmms_buf_t *b, char c);
void nmms_buf_put_u64(nmms_buf_t *b, uint64_t v);
void nmms_buf_put_json_str(nmms_buf_t *b, const char *s, size_t n);

/* --------------------------------------------------------------------------
 * Exact 40-digit rational Q01 in [0, 1] (base 10^9 limbs, zero overflow)
 * -------------------------------------------------------------------------- */

typedef struct {
    uint32_t d[5]; /* little-endian base 10^9 (up to 45 digits >= 40) */
} nmms_u135_t;

typedef struct {
    nmms_u135_t num;
    nmms_u135_t den;
} nmms_q01_t;

nmms_q01_t nmms_q01_zero(void);
int nmms_q01_parse(const char *s, size_t len, nmms_q01_t *out, char *err, size_t err_cap);
bool nmms_q01_le(const nmms_q01_t *a, const nmms_q01_t *b);
void nmms_q01_format(const nmms_q01_t *q, nmms_buf_t *out);

/* --------------------------------------------------------------------------
 * Strict RFC 8259 JSON AST
 * -------------------------------------------------------------------------- */

typedef enum {
    NMMS_J_NULL = 0,
    NMMS_J_BOOL = 1,
    NMMS_J_NUM = 2,
    NMMS_J_STR = 3,
    NMMS_J_ARR = 4,
    NMMS_J_OBJ = 5
} nmms_jtype_t;

typedef struct nmms_json nmms_json_t;

typedef struct {
    nmms_str_t key;
    nmms_json_t *val;
} nmms_jkv_t;

struct nmms_json {
    nmms_jtype_t type;
    bool bval;
    nmms_str_t sval; /* string payload or raw JSON number token */
    nmms_json_t **items;
    nmms_jkv_t *kvs;
    size_t len;
};

bool nmms_valid_utf8(const char *s, size_t len);
void nmms_utf8_trunc(char *buf);
int nmms_prescan(const char *s, size_t len, size_t max_depth, char *err, size_t err_cap);
int nmms_json_parse(nmms_arena_t *a, const char *s, size_t len,
                    nmms_json_t **out, char *err);
const nmms_json_t *nmms_json_field(const nmms_json_t *obj, const char *key);
void nmms_json_write(const nmms_json_t *j, nmms_buf_t *out);
int nmms_json_write_canonical(nmms_arena_t *a, const nmms_json_t *j, nmms_buf_t *out, char *err);

/* --------------------------------------------------------------------------
 * Parsed NMMS structures (base, certificates, refutation steps, derivations)
 * -------------------------------------------------------------------------- */

typedef struct nmms_cert nmms_cert_t;
struct nmms_cert {
    bool is_ax;
    bool left;
    bool keep;
    const nmms_formula_t *principal;
    const nmms_cert_t *c[3];
};

typedef struct {
    bool left;
    const nmms_formula_t *phi;
    size_t idx;
} nmms_step_t;

typedef struct {
    nmms_entry_t *entries;
    nmms_q01_t *weights;
    bool *has_weight;
    size_t len;
    nmms_str_t *language;
    size_t lang_len;
    size_t *lang_slots;
    size_t lang_cap;
    bool has_language;
} nmms_parsed_base_t;

typedef struct {
    const nmms_formula_t **premises;
    size_t prem_len;
    const nmms_formula_t *conclusion;
    const nmms_cert_t *cert;
} nmms_deriv_step_t;

/* --------------------------------------------------------------------------
 * Core NMMS engine (c/nmms_core.c)
 * -------------------------------------------------------------------------- */

bool nmms_str_eq(nmms_str_t a, nmms_str_t b);
bool nmms_str_in(nmms_str_t needle, const nmms_str_t *hay, size_t len);
bool nmms_str_in_b(nmms_arena_t *a, nmms_str_t needle, const nmms_str_t *hay, size_t len);
bool nmms_str_subset(const nmms_str_t *x, size_t xlen, const nmms_str_t *y, size_t ylen);
bool nmms_str_set_eq(const nmms_str_t *x, size_t xlen, const nmms_str_t *y, size_t ylen);
uint64_t nmms_str_set_hash(nmms_arena_t *a, const nmms_str_t *xs, size_t len);
bool nmms_formula_eq(const nmms_formula_t *a, const nmms_formula_t *b);
bool nmms_formula_in(const nmms_formula_t *phi, const nmms_formula_t *const *list, size_t len);
bool nmms_formula_in_b(nmms_arena_t *a, const nmms_formula_t *phi,
                       const nmms_formula_t *const *list, size_t len);
bool nmms_all_atomic(const nmms_formula_t *const *fs, size_t len);

/* Compiled base for fast leaf checks (64-bit mask fast path when <= 64 atoms). */
typedef struct {
    uint64_t ant_mask;
    uint64_t con_mask;
    uint64_t left_mask;
    uint64_t right_mask;
    uint64_t *pair_ant;
    uint64_t *pair_con;
    size_t pairs_len;
    nmms_rob_kind_t rob_kind;
} nmms_fast_entry_t;

typedef struct {
    const nmms_base_t *raw;
    bool use_mask;
    nmms_str_t *atoms;
    size_t atom_count;
    nmms_fast_entry_t *fast;
} nmms_compiled_base_t;

int nmms_validate_base(const nmms_base_t *base);
int nmms_validate_sequent(const nmms_sequent_t *seq);
int nmms_compile_base(nmms_arena_t *a, const nmms_base_t *base, nmms_compiled_base_t *out);
bool nmms_axiom_check(nmms_arena_t *a, const nmms_compiled_base_t *cb, const nmms_sequent_t *seq);
int nmms_prove_and_refute(nmms_arena_t *a, const nmms_compiled_base_t *cb,
                          const nmms_sequent_t *seq, nmms_eval_out_t *out);
int nmms_fast_prove(nmms_arena_t *a, const nmms_compiled_base_t *cb, const nmms_sequent_t *seq);
int nmms_check_cert(nmms_arena_t *a, const nmms_compiled_base_t *cb,
                    const nmms_cert_t *cert, const nmms_sequent_t *seq);
int nmms_compute_degree(nmms_arena_t *a, const nmms_base_t *base, const nmms_q01_t *weights,
                        const nmms_sequent_t *seq, nmms_q01_t *out_deg);

typedef struct {
    const nmms_base_t *base;
    const nmms_formula_t *const *initial;
    size_t init_len;
    const nmms_deriv_step_t *steps;
    size_t step_len;
    const nmms_str_t *closure;
    size_t cl_len;
    const nmms_formula_t *claim;
} nmms_closure_req_t;

/* Closure checking helpers (c/nmms_base.c & c/nmms_wire.c) */
bool nmms_entry_fires_on_b(nmms_arena_t *a, const nmms_entry_t *e,
                           const nmms_str_t *cl, size_t cl_len);
int nmms_check_derivation(nmms_arena_t *a, const nmms_closure_req_t *req, char *reason_out);
int nmms_check_closure_refutation(nmms_arena_t *a, const nmms_closure_req_t *req,
                                  char *reason_out);

/* Parsing helpers shared with c/nmms_wire.c */
int nmms_parse_str_list(nmms_arena_t *a, const nmms_json_t *j, nmms_str_t **out,
                        size_t *out_len, char *err);
int nmms_parse_formula(nmms_arena_t *a, const nmms_json_t *j, const nmms_formula_t **out,
                       char *err);
int nmms_parse_base(nmms_arena_t *a, const nmms_json_t *j, nmms_parsed_base_t *out, char *err);
int nmms_parse_cert(nmms_arena_t *a, const nmms_json_t *j, const nmms_cert_t **out, char *err);
int nmms_check_lang_atoms(const nmms_parsed_base_t *pb, const char *what,
                          const nmms_str_t *atoms, size_t len, char *err);
int nmms_check_lang_formulas(const nmms_parsed_base_t *pb, const char *what,
                             const nmms_formula_t *const *fs, size_t len, char *err);
int nmms_check_lang_cert(const nmms_parsed_base_t *pb, const nmms_cert_t *c, char *err);

/* Wire / closure handler (c/nmms_wire.c) */
void nmms_sha256_hex(const uint8_t *msg, size_t len, char out_hex[65]);
int nmms_handle_closure(nmms_arena_t *a, const nmms_json_t *root, const nmms_json_t *id,
                        nmms_buf_t *out, char *err);

#endif /* NMMS_INTERNAL_H */
