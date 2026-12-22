/*
 * nmms_test.c — Native C99 unit tests for libnmms (JSONL ABI + structured API).
 */

#include "nmms.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

static void expect_contains(const char *query, const char *needle) {
    char *res = nmms_eval_json(query, strlen(query));
    assert(res != NULL);
    if (strstr(res, needle) == NULL) {
        fprintf(stderr, "FAIL:\n  query:  %s\n  expect: %s\n  got:    %s\n", query, needle, res);
        nmms_free(res);
        assert(0);
    }
    nmms_free(res);
}

static void test_json_abi(void) {
    assert(nmms_version() != NULL && strlen(nmms_version()) > 0u);

    /* No hidden Containment: p => p is underivable over empty base. */
    expect_contains(
        "{\"id\":1,\"base\":{\"language\":[\"p\"],\"consequences\":[]},"
        "\"antecedent\":[{\"atom\":\"p\"}],\"consequent\":[{\"atom\":\"p\"}]}",
        "\"derivable\":false");

    /* Guarded entry with defeater and exclusion pair. */
    expect_contains(
        "{\"id\":2,\"base\":{\"language\":[\"p\",\"q\",\"r\",\"s\"],"
        "\"consequences\":[{\"antecedent\":[\"p\"],\"consequent\":[\"q\"],"
        "\"robustness\":{\"kind\":\"guarded\",\"unless\":{\"antecedent\":[\"r\"],"
        "\"pairs\":[{\"antecedent\":[\"s\"],\"consequent\":[\"q\"]}]}}}]},"
        "\"antecedent\":[{\"atom\":\"p\"}],\"consequent\":[{\"atom\":\"q\"}]}",
        "\"derivable\":true");
    expect_contains(
        "{\"id\":3,\"base\":{\"language\":[\"p\",\"q\",\"r\",\"s\"],"
        "\"consequences\":[{\"antecedent\":[\"p\"],\"consequent\":[\"q\"],"
        "\"robustness\":{\"kind\":\"guarded\",\"unless\":{\"antecedent\":[\"r\"],"
        "\"pairs\":[{\"antecedent\":[\"s\"],\"consequent\":[\"q\"]}]}}}]},"
        "\"antecedent\":[{\"atom\":\"p\"},{\"atom\":\"s\"}],\"consequent\":[{\"atom\":\"q\"}]}",
        "\"derivable\":false");

    /* Duplicate key and unpaired surrogate rejection. */
    expect_contains(
        "{\"id\":1,\"base\":{\"consequences\":[]},\"antecedent\":[{\"atom\":\"r\","
        "\"\\u0061tom\":\"p\"}],\"consequent\":[]}",
        "repeats a key");
    expect_contains(
        "{\"id\":1,\"base\":{\"consequences\":[]},\"antecedent\":[{\"atom\":\"\\uDC80\"}],"
        "\"consequent\":[]}",
        "unpaired UTF-16 surrogate escape");

    /* Possibilistic 40-digit rational weights & degree. */
    expect_contains(
        "{\"id\":4,\"base\":{\"language\":[\"p\",\"q\",\"r\"],"
        "\"consequences\":["
        "{\"antecedent\":[\"p\"],\"consequent\":[\"q\"],\"weight\":\"9999999999999999999999999999999999999998/9999999999999999999999999999999999999999\"},"
        "{\"antecedent\":[\"p\"],\"consequent\":[\"r\"],\"weight\":\"1/2\"},"
        "{\"antecedent\":[\"p\"],\"consequent\":[\"q\",\"r\"],\"weight\":\"1/2\"}]},"
        "\"antecedent\":[{\"atom\":\"p\"}],\"consequent\":[{\"conj\":[{\"atom\":\"q\"},{\"atom\":\"r\"}]}],"
        "\"degree\":true}",
        "\"degree\":\"1/2\"");

    /* Batch JSONL with blank lines. */
    const char *batch =
        "\n"
        "{\"id\":10,\"base\":{\"consequences\":[{\"antecedent\":[\"p\"],\"consequent\":[\"q\"]}]},"
        "\"antecedent\":[{\"atom\":\"p\"}],\"consequent\":[{\"atom\":\"q\"}]}\n"
        "   \r\n"
        "{\"id\":11,\"base\":{\"consequences\":[]},\"antecedent\":[],\"consequent\":[]}\n";
    char *bout = nmms_eval_batch_jsonl(batch, strlen(batch));
    assert(bout != NULL);
    assert(strstr(bout, "\"id\":10") != NULL && strstr(bout, "\"derivable\":true") != NULL);
    assert(strstr(bout, "\"id\":11") != NULL && strstr(bout, "\"derivable\":false") != NULL);
    nmms_free(bout);
}

static void test_structured_api(void) {
    nmms_str_t p = {"p", 1u}, q = {"q", 1u}, r = {"r", 1u};
    nmms_formula_t fp = {NMMS_ATOM, p, NULL, NULL};
    nmms_formula_t fq = {NMMS_ATOM, q, NULL, NULL};
    nmms_formula_t fr = {NMMS_ATOM, r, NULL, NULL};
    nmms_formula_t f_qr = {NMMS_CONJ, {NULL, 0u}, &fq, &fr};

    nmms_str_t ant1[1] = {p}, con1[1] = {q};
    nmms_str_t ant2[1] = {p}, con2[1] = {r};
    nmms_str_t ant3[1] = {p}, con3[2] = {q, r};
    nmms_entry_t entries[3] = {
        {ant1, 1u, con1, 1u, NMMS_ROB_EXACT, {NULL, 0u, NULL, 0u, NULL, 0u}},
        {ant2, 1u, con2, 1u, NMMS_ROB_EXACT, {NULL, 0u, NULL, 0u, NULL, 0u}},
        {ant3, 1u, con3, 2u, NMMS_ROB_EXACT, {NULL, 0u, NULL, 0u, NULL, 0u}}
    };
    nmms_base_t base = {entries, 3u};

    const nmms_formula_t *seq_ant[1] = {&fp};
    const nmms_formula_t *seq_con[1] = {&f_qr};
    nmms_sequent_t seq = {seq_ant, 1u, seq_con, 1u};

    nmms_eval_out_t out;
    assert(nmms_decide(&base, &seq, &out) == 0);
    assert(out.derivable == true);

    const char *weights[3] = {"1", "1/2", "1/2"};
    char deg_buf[96];
    int drc = nmms_decide_weighted_degree(&base, weights, &seq, deg_buf, sizeof(deg_buf));
    assert(drc == 1);
    assert(strcmp(deg_buf, "1/2") == 0);

    const nmms_formula_t *bad_ant[1] = {&fq};
    const nmms_formula_t *bad_con[1] = {&fp};
    nmms_sequent_t bad_seq = {bad_ant, 1u, bad_con, 1u};
    assert(nmms_decide(&base, &bad_seq, &out) == 0);
    assert(out.derivable == false && out.refute_ok == true && out.refute_len == 0u);
    assert(nmms_decide_weighted_degree(&base, weights, &bad_seq, deg_buf, sizeof(deg_buf)) == 0);
}

int main(void) {
    test_json_abi();
    test_structured_api();
    printf("nmms_test: all checks passed (version %s)\n", nmms_version());
    return 0;
}
