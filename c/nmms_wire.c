/*
 * nmms_wire.c — FIPS 180-4 SHA-256 and `op: "closure"` verification handler
 *               matching LeanNmms/Wire.lean and Main.lean lines 388-426.
 */

#include "nmms_internal.h"
#include <stdio.h>
#include <string.h>

/* --------------------------------------------------------------------------
 * FIPS 180-4 SHA-256
 * -------------------------------------------------------------------------- */

static const uint32_t SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static uint32_t rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_block(uint32_t h[8], const uint8_t blk[64]) {
    uint32_t w[64];
    for (size_t t = 0; t < 16u; t++) {
        size_t b = 4u * t;
        w[t] = ((uint32_t)blk[b] << 24) | ((uint32_t)blk[b + 1u] << 16)
               | ((uint32_t)blk[b + 2u] << 8) | (uint32_t)blk[b + 3u];
    }
    for (size_t t = 16u; t < 64u; t++) {
        uint32_t x = w[t - 15u];
        uint32_t y = w[t - 2u];
        uint32_t s0 = rotr32(x, 7u) ^ rotr32(x, 18u) ^ (x >> 3);
        uint32_t s1 = rotr32(y, 17u) ^ rotr32(y, 19u) ^ (y >> 10);
        w[t] = w[t - 16u] + s0 + w[t - 7u] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
    uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
    for (size_t t = 0; t < 64u; t++) {
        uint32_t S1 = rotr32(e, 6u) ^ rotr32(e, 11u) ^ rotr32(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = hh + S1 + ch + SHA256_K[t] + w[t];
        uint32_t S0 = rotr32(a, 2u) ^ rotr32(a, 13u) ^ rotr32(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        hh = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
    }
    h[0] += a;
    h[1] += b;
    h[2] += c;
    h[3] += d;
    h[4] += e;
    h[5] += f;
    h[6] += g;
    h[7] += hh;
}

void nmms_sha256_hex(const uint8_t *msg, size_t len, char out_hex[65]) {
    static const char hex[] = "0123456789abcdef";
    uint32_t h[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    size_t pos = 0;
    while (pos + 64u <= len) {
        sha256_block(h, msg + pos);
        pos += 64u;
    }
    uint8_t tail[128];
    memset(tail, 0, sizeof(tail));
    size_t rem = len - pos;
    if (rem > 0u) {
        memcpy(tail, msg + pos, rem);
    }
    tail[rem] = 0x80u;
    size_t total_tail = (rem < 56u) ? 64u : 128u;
    uint64_t bit_len = (uint64_t)len * 8ULL;
    for (size_t i = 0; i < 8u; i++) {
        tail[total_tail - 8u + i] = (uint8_t)(bit_len >> (8u * (7u - i)));
    }
    sha256_block(h, tail);
    if (total_tail == 128u) {
        sha256_block(h, tail + 64u);
    }
    for (size_t i = 0; i < 8u; i++) {
        for (size_t n = 0; n < 8u; n++) {
            out_hex[i * 8u + n] = hex[(h[i] >> (4u * (7u - n))) & 0xfu];
        }
    }
    out_hex[64] = '\0';
}

/* --------------------------------------------------------------------------
 * op: "closure" handler
 * -------------------------------------------------------------------------- */

static void write_closure_reply(nmms_buf_t *out, const nmms_json_t *id,
                                const nmms_json_t *given_hash, bool accepted,
                                int in_closure_tri, const char *reason) {
    nmms_buf_puts(out, "{\"accepted\":");
    nmms_buf_puts(out, accepted ? "true" : "false");
    nmms_buf_puts(out, ",\"id\":");
    nmms_json_write(id, out);
    nmms_buf_puts(out, ",\"in_closure\":");
    if (in_closure_tri < 0) {
        nmms_buf_puts(out, "null");
    } else {
        nmms_buf_puts(out, in_closure_tri ? "true" : "false");
    }
    if (reason != NULL) {
        nmms_buf_puts(out, ",\"reason\":");
        nmms_buf_put_json_str(out, reason, strlen(reason));
    }
    nmms_buf_puts(out, ",\"request_hash\":");
    nmms_json_write(given_hash, out);
    nmms_buf_putc(out, '}');
}

static int parse_deriv_steps(nmms_arena_t *a, const nmms_json_t *arr,
                             nmms_deriv_step_t **out_steps, size_t *out_len, char *err) {
    if (arr == NULL || arr->type != NMMS_J_ARR) {
        snprintf(err, NMMS_ERR_CAP, "array expected");
        return -1;
    }
    nmms_deriv_step_t *steps = NULL;
    if (arr->len > 0u) {
        steps = (nmms_deriv_step_t *)nmms_arena_calloc(a, arr->len, sizeof(nmms_deriv_step_t));
        if (steps == NULL) {
            snprintf(err, NMMS_ERR_CAP, "out of memory");
            return -1;
        }
    }
    for (size_t i = 0; i < arr->len; i++) {
        const nmms_json_t *sj = arr->items[i];
        if (sj->type != NMMS_J_OBJ) {
            snprintf(err, NMMS_ERR_CAP, "object expected");
            return -1;
        }
        const nmms_json_t *pj = nmms_json_field(sj, "premises");
        const nmms_json_t *cj = nmms_json_field(sj, "conclusion");
        const nmms_json_t *kj = nmms_json_field(sj, "cert");
        if (pj == NULL || pj->type != NMMS_J_ARR || cj == NULL || kj == NULL) {
            snprintf(err, NMMS_ERR_CAP, "step needs premises, conclusion, and cert");
            return -1;
        }
        const nmms_formula_t **prems = NULL;
        if (pj->len > 0u) {
            prems = (const nmms_formula_t **)nmms_arena_calloc(
                a, pj->len, sizeof(const nmms_formula_t *));
            if (prems == NULL) {
                snprintf(err, NMMS_ERR_CAP, "out of memory");
                return -1;
            }
            for (size_t j = 0; j < pj->len; j++) {
                if (nmms_parse_formula(a, pj->items[j], &prems[j], err) != 0) {
                    return -1;
                }
            }
        }
        const nmms_formula_t *conc = NULL;
        const nmms_cert_t *cert = NULL;
        if (nmms_parse_formula(a, cj, &conc, err) != 0
            || nmms_parse_cert(a, kj, &cert, err) != 0) {
            return -1;
        }
        steps[i] = (nmms_deriv_step_t){prems, pj->len, conc, cert};
    }
    *out_steps = steps;
    *out_len = arr->len;
    return 0;
}

static int check_steps_language(const nmms_parsed_base_t *pb, const nmms_deriv_step_t *steps,
                                size_t len, char *err) {
    for (size_t i = 0; i < len; i++) {
        if (nmms_check_lang_formulas(pb, "the certificate", &steps[i].conclusion, 1u, err) != 0
            || nmms_check_lang_formulas(pb, "the certificate",
                                        steps[i].premises, steps[i].prem_len, err) != 0
            || nmms_check_lang_cert(pb, steps[i].cert, err) != 0) {
            return -1;
        }
    }
    return 0;
}

static int compute_closure_digest(nmms_arena_t *a, const nmms_json_t *root,
                                  char out_hex[65], char *err) {
    const nmms_json_t *jb = nmms_json_field(root, "base");
    const nmms_json_t *ji = nmms_json_field(root, "initial_premises");
    const nmms_json_t *jc = nmms_json_field(root, "claim");
    if (jb == NULL || ji == NULL || jc == NULL) {
        snprintf(err, NMMS_ERR_CAP, "closure query needs base, initial_premises, and claim");
        return -1;
    }
    nmms_json_t op_val;
    memset(&op_val, 0, sizeof(op_val));
    op_val.type = NMMS_J_STR;
    op_val.sval.data = "closure";
    op_val.sval.len = 7u;
    nmms_jkv_t kvs[4] = {
        {{"base", 4u}, (nmms_json_t *)jb},
        {{"claim", 5u}, (nmms_json_t *)jc},
        {{"initial_premises", 16u}, (nmms_json_t *)ji},
        {{"op", 2u}, &op_val}
    };
    nmms_json_t bound;
    memset(&bound, 0, sizeof(bound));
    bound.type = NMMS_J_OBJ;
    bound.kvs = kvs;
    bound.len = 4u;
    nmms_buf_t canon;
    nmms_buf_init(&canon);
    int rc = nmms_json_write_canonical(a, &bound, &canon, err);
    if (rc == 0 && !canon.oom) {
        nmms_sha256_hex((const uint8_t *)canon.data, canon.len, out_hex);
    } else if (canon.oom) {
        snprintf(err, NMMS_ERR_CAP, "out of memory");
        rc = -1;
    }
    nmms_buf_free(&canon);
    return rc;
}

static int parse_closure_formulas(nmms_arena_t *a, const nmms_json_t *arr,
                                  const nmms_formula_t ***out, size_t *out_len, char *err) {
    if (arr == NULL || arr->type != NMMS_J_ARR) {
        snprintf(err, NMMS_ERR_CAP, "array expected");
        return -1;
    }
    const nmms_formula_t **fs = NULL;
    if (arr->len > 0u) {
        fs = (const nmms_formula_t **)nmms_arena_calloc(
            a, arr->len, sizeof(const nmms_formula_t *));
        if (fs == NULL) {
            snprintf(err, NMMS_ERR_CAP, "out of memory");
            return -1;
        }
        for (size_t i = 0; i < arr->len; i++) {
            if (nmms_parse_formula(a, arr->items[i], &fs[i], err) != 0) {
                return -1;
            }
        }
    }
    *out = fs;
    *out_len = arr->len;
    return 0;
}

/* --------------------------------------------------------------------------
 * Closure derivation & refutation checking (LeanNmms/Derivation.lean)
 * -------------------------------------------------------------------------- */

static int run_deriv_steps(nmms_arena_t *a, const nmms_closure_req_t *req,
                           const nmms_formula_t ***avail_out, size_t *avail_len_out,
                           char *reason_out) {
    nmms_compiled_base_t cb;
    if (nmms_compile_base(a, req->base, &cb) != 0) {
        a->oom = 1;
        return NMMS_ERR_OOM;
    }
    if (req->init_len > SIZE_MAX - req->step_len) {
        a->oom = 1;
        return NMMS_ERR_OOM;
    }
    size_t cap = req->init_len + req->step_len;
    const nmms_formula_t **avail = (const nmms_formula_t **)nmms_arena_calloc(
        a, (cap > 0u ? cap : 1u), sizeof(const nmms_formula_t *));
    if (avail == NULL) {
        return NMMS_ERR_OOM;
    }
    for (size_t i = 0; i < req->init_len; i++) {
        avail[i] = req->initial[i];
    }
    size_t avail_len = req->init_len;
    for (size_t k = 0; k < req->step_len; k++) {
        const nmms_deriv_step_t *st = &req->steps[k];
        for (size_t j = 0; j < st->prem_len; j++) {
            bool found = nmms_formula_in_b(a, st->premises[j], avail, avail_len);
            if (a->limit_hit) {
                return NMMS_ERR_LIMIT;
            }
            if (!found) {
                snprintf(reason_out, NMMS_ERR_CAP,
                         "step %zu: premise is neither an initial premise nor concluded "
                         "by an earlier step", k);
                return 0;
            }
        }
        const nmms_formula_t *con_one[1] = {st->conclusion};
        nmms_sequent_t step_seq = {st->premises, st->prem_len, con_one, 1u};
        int crc = nmms_check_cert(a, &cb, st->cert, &step_seq);
        if (crc < 0 || a->oom || a->limit_hit) {
            return (crc == NMMS_ERR_LIMIT || a->limit_hit) ? NMMS_ERR_LIMIT : NMMS_ERR_OOM;
        }
        if (crc == 0) {
            snprintf(reason_out, NMMS_ERR_CAP,
                     "step %zu: its local proof does not check "
                     "(premises => conclusion is not shown derivable)", k);
            return 0;
        }
        avail[avail_len++] = st->conclusion;
    }
    *avail_out = avail;
    *avail_len_out = avail_len;
    return 1;
}

int nmms_check_derivation(nmms_arena_t *a, const nmms_closure_req_t *req, char *reason_out) {
    const nmms_formula_t **avail = NULL;
    size_t avail_len = 0;
    int rc = run_deriv_steps(a, req, &avail, &avail_len, reason_out);
    if (rc <= 0) {
        return rc;
    }
    bool found = nmms_formula_in_b(a, req->claim, avail, avail_len);
    if (a->limit_hit) {
        return NMMS_ERR_LIMIT;
    }
    if (found) {
        return 1;
    }
    snprintf(reason_out, NMMS_ERR_CAP, "the steps check but never conclude the claim");
    return 0;
}

static int check_refut_saturation(nmms_arena_t *a, const nmms_closure_req_t *req,
                                  char *reason_out) {
    for (size_t i = 0; i < req->init_len; i++) {
        bool in_cl = nmms_str_in_b(a, req->initial[i]->atom, req->closure, req->cl_len);
        if (a->limit_hit) {
            return NMMS_ERR_LIMIT;
        }
        if (!in_cl) {
            snprintf(reason_out, NMMS_ERR_CAP, "the listed closure leaves out an initial premise");
            return 0;
        }
    }
    bool claim_in = nmms_str_in_b(a, req->claim->atom, req->closure, req->cl_len);
    if (a->limit_hit) {
        return NMMS_ERR_LIMIT;
    }
    if (claim_in) {
        snprintf(reason_out, NMMS_ERR_CAP, "the listed closure contains the claim");
        return 0;
    }
    for (size_t i = 0; i < req->base->len; i++) {
        bool fires = nmms_entry_fires_on_b(a, &req->base->entries[i], req->closure, req->cl_len);
        if (a->limit_hit) {
            return NMMS_ERR_LIMIT;
        }
        if (fires) {
            snprintf(reason_out, NMMS_ERR_CAP,
                     "not saturated: a base entry licenses a conclusion outside the listed closure");
            return 0;
        }
    }
    return 1;
}

int nmms_check_closure_refutation(nmms_arena_t *a, const nmms_closure_req_t *req,
                                  char *reason_out) {
    if (req->claim->kind != NMMS_ATOM) {
        snprintf(reason_out, NMMS_ERR_CAP, "closure refutations need an atomic claim");
        return 0;
    }
    if (!nmms_all_atomic(req->initial, req->init_len)) {
        snprintf(reason_out, NMMS_ERR_CAP, "closure refutations need atomic initial premises");
        return 0;
    }
    int src = check_refut_saturation(a, req, reason_out);
    if (src <= 0) {
        return src;
    }
    const nmms_formula_t **avail = NULL;
    size_t avail_len = 0;
    int rc = run_deriv_steps(a, req, &avail, &avail_len, reason_out);
    if (rc <= 0) {
        return rc;
    }
    for (size_t i = 0; i < req->cl_len; i++) {
        nmms_formula_t atom_f = {NMMS_ATOM, req->closure[i], NULL, NULL};
        bool reached = nmms_formula_in_b(a, &atom_f, avail, avail_len);
        if (a->limit_hit) {
            return NMMS_ERR_LIMIT;
        }
        if (!reached) {
            snprintf(reason_out, NMMS_ERR_CAP, "the steps never reach a listed atom");
            return 0;
        }
    }
    return 1;
}

typedef struct {
    const nmms_parsed_base_t *pb;
    const nmms_json_t *certj;
    const nmms_json_t *id;
    const nmms_json_t *given;
    nmms_buf_t *out;
} closure_io_t;

static int dispatch_closure_kind(nmms_arena_t *a, const closure_io_t *io,
                                 nmms_closure_req_t *req, char *err) {
    const nmms_json_t *kj = nmms_json_field(io->certj, "kind");
    char reason[NMMS_ERR_CAP];
    reason[0] = '\0';
    if (kj->sval.len == 10u && memcmp(kj->sval.data, "derivation", 10u) == 0) {
        int rc = nmms_check_derivation(a, req, reason);
        if (rc < 0 || a->oom || a->limit_hit) {
            snprintf(err, NMMS_ERR_CAP,
                     (rc == NMMS_ERR_LIMIT || a->limit_hit)
                         ? "proof search work limit exceeded"
                         : "out of memory");
            return -1;
        }
        nmms_utf8_trunc(reason);
        bool ok = (rc == 1);
        write_closure_reply(io->out, io->id, io->given, ok, ok ? 1 : -1, ok ? NULL : reason);
        return 0;
    }
    if (kj->sval.len == 18u && memcmp(kj->sval.data, "closure-refutation", 18u) == 0) {
        nmms_str_t *cl = NULL;
        size_t cl_len = 0;
        if (nmms_parse_str_list(a, nmms_json_field(io->certj, "closure"),
                                &cl, &cl_len, err) != 0
            || nmms_check_lang_atoms(io->pb, "the listed closure", cl, cl_len, err) != 0) {
            return -1;
        }
        req->closure = cl;
        req->cl_len = cl_len;
        int rc = nmms_check_closure_refutation(a, req, reason);
        if (rc < 0 || a->oom || a->limit_hit) {
            snprintf(err, NMMS_ERR_CAP,
                     (rc == NMMS_ERR_LIMIT || a->limit_hit)
                         ? "proof search work limit exceeded"
                         : "out of memory");
            return -1;
        }
        nmms_utf8_trunc(reason);
        bool ok = (rc == 1);
        write_closure_reply(io->out, io->id, io->given, ok, ok ? 0 : -1, ok ? NULL : reason);
        return 0;
    }
    snprintf(err, NMMS_ERR_CAP, "unknown certificate kind");
    return -1;
}

int nmms_handle_closure(nmms_arena_t *a, const nmms_json_t *root, const nmms_json_t *id,
                        nmms_buf_t *out, char *err) {
    nmms_json_t null_node;
    memset(&null_node, 0, sizeof(null_node));
    const nmms_json_t *given = nmms_json_field(root, "request_hash");
    if (given == NULL) {
        given = &null_node;
    }
    char expected[65];
    if (compute_closure_digest(a, root, expected, err) != 0) {
        return -1;
    }
    if (given->type != NMMS_J_STR || given->sval.len != 64u
        || memcmp(given->sval.data, expected, 64u) != 0) {
        write_closure_reply(out, id, given, false, -1,
                            "request_hash does not match the canonical hash of op, base, "
                            "initial_premises and claim");
        return 0;
    }
    nmms_parsed_base_t pb;
    const nmms_formula_t **initial = NULL;
    size_t init_len = 0;
    const nmms_formula_t *claim = NULL;
    if (nmms_parse_base(a, nmms_json_field(root, "base"), &pb, err) != 0
        || parse_closure_formulas(a, nmms_json_field(root, "initial_premises"),
                                  &initial, &init_len, err) != 0
        || nmms_parse_formula(a, nmms_json_field(root, "claim"), &claim, err) != 0) {
        return -1;
    }
    const nmms_json_t *certj = nmms_json_field(root, "certificate");
    const nmms_json_t *kj = nmms_json_field(certj, "kind");
    if (certj == NULL || certj->type != NMMS_J_OBJ || kj == NULL || kj->type != NMMS_J_STR) {
        snprintf(err, NMMS_ERR_CAP, "certificate needs object with string kind");
        return -1;
    }
    nmms_deriv_step_t *steps = NULL;
    size_t step_len = 0;
    if (parse_deriv_steps(a, nmms_json_field(certj, "steps"), &steps, &step_len, err) != 0
        || nmms_check_lang_formulas(&pb, "the initial premises", initial, init_len, err) != 0
        || nmms_check_lang_formulas(&pb, "the claim", &claim, 1u, err) != 0
        || check_steps_language(&pb, steps, step_len, err) != 0) {
        return -1;
    }
    nmms_base_t base = {pb.entries, pb.len};
    nmms_closure_req_t req = {&base, initial, init_len, steps, step_len, NULL, 0u, claim};
    closure_io_t io = {&pb, certj, id, given, out};
    return dispatch_closure_kind(a, &io, &req, err);
}
