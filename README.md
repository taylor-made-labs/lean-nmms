# lean-nmms

[![CI](https://github.com/taylor-made-labs/lean-nmms/actions/workflows/ci.yml/badge.svg)](https://github.com/taylor-made-labs/lean-nmms/actions/workflows/ci.yml)

**A machine-checked, zero-dependency Lean 4 rule checker for defeasible logic**
(rules of thumb that can be overridden by exceptions). It formalizes Hlobil &
Brandom's **NMMS** nonmonotonic sequent calculus (*Reasons for Logic, Logic for
Reasons*, Routledge 2025), proves its decision procedure sound and complete,
produces checkable proof and refutation certificates, supports exact rational
confidence weights, and differential-tests against
[pyNMMS](https://github.com/bradleypallen/pyNMMS).

### Why this exists & who it's for

Classical logic cannot cleanly model exceptions: once `bird → flies` holds,
adding `penguin` cannot take it back. Nonmonotonic rule engines handle
exceptions, but are notoriously subtle to implement without silently smuggling
in classical shortcuts.

- **Use `lean-nmms` if** you want a mathematically verified reference oracle
  for exception-bearing rules (guardrail/policy verification, logic research,
  differential-testing a faster solver, or checking untrusted proof/refutation
  certificates in one linear pass).
- **Don't use `lean-nmms` as-is if** you need a high-throughput solver for
  thousands of rules or arithmetic constraints. The verified core intentionally
  uses simple `List`-based sets without memoization to keep the Lean proofs
  short and auditable (pair a fast certifying solver with this checker, or use
  an ASP/SMT solver like `clingo`/`Z3` for large scale).

### Assurance summary

- **Zero dependencies (no Mathlib)** — pinned Lean 4.34.1 (`lean-toolchain`).
- **Zero `sorry`, `admit`, `native_decide`, `extern`, or custom `axiom`** — all
  1,599 project constants across 7,899 reachable declarations depend only on
  `propext`, `Classical.choice`, and `Quot.sound` (`tests/AllConstantsAxioms.lean`),
  replayed in CI with `leanchecker`.
- **Differential tested against pyNMMS 0.15.1** on 7,000 generated cases (0
  disagreements once pyNMMS's built-in Containment axiom is accounted for).

## Quickstart

Install [elan](https://github.com/leanprover/elan), then build the library and
`nmms-lean` executable:

```sh
lake build
```

Run three queries over standard input using one guarded rule (*"birds fly,
unless penguin"*):
1. `bird ⇒ flies` — **true** (the rule fires).
2. `bird, penguin ⇒ flies` — **false** (the exception defeats the rule, and
   `nmms-lean` returns a verified refutation).
3. `bird ⇒ bird` over an empty rule base — **false** (even `A ⇒ A` is never
   assumed unless explicitly supplied in the base).

```sh
cat <<'EOF' | .lake/build/bin/nmms-lean
{"id":"bird-flies","base":{"language":["bird","flies","penguin"],"consequences":[{"antecedent":["bird"],"consequent":["flies"],"robustness":{"kind":"guarded","unless":{"antecedent":["penguin"]}}}]},"antecedent":[{"atom":"bird"}],"consequent":[{"atom":"flies"}]}
{"id":"penguin-exception","base":{"language":["bird","flies","penguin"],"consequences":[{"antecedent":["bird"],"consequent":["flies"],"robustness":{"kind":"guarded","unless":{"antecedent":["penguin"]}}}]},"antecedent":[{"atom":"bird"},{"atom":"penguin"}],"consequent":[{"atom":"flies"}]}
{"id":"no-hidden-identity","base":{"language":["bird"],"consequences":[]},"antecedent":[{"atom":"bird"}],"consequent":[{"atom":"bird"}]}
EOF
```

Expected output:

```json
{"cert_ok":null,"derivable":true,"id":"bird-flies","refute_len":null,"refute_ok":null}
{"cert_ok":null,"derivable":false,"id":"penguin-exception","refute_len":0,"refute_ok":true}
{"cert_ok":null,"derivable":false,"id":"no-hidden-identity","refute_len":0,"refute_ok":true}
```

## What NMMS is

NMMS is the nonmonotonic multi-succedent sequent calculus of Ulf Hlobil and
Robert Brandom (*Reasons for Logic, Logic for Reasons*, Routledge 2025,
chapter 3, pp. 108–111). It is a logic for logical expressivists: the logical
vocabulary (negation, conjunction, disjunction, implication) is added on top
of a *base* of material consequences between atomic sentences, such as "p,
therefore q", and makes explicit what the base already contains. A sequent
`Γ ⇒ Δ` has a set of sentences on each side, read as "it is out of order to
accept everything in Γ while rejecting everything in Δ".

The axioms are exactly the atomic sequents in the base, and nothing else.
In particular Containment (a sentence on both sides) is not an axiom unless
the base contains it: over a base without `p |~ p`, `p ⇒ p` is not
derivable, and over the empty base nothing is derivable at all. The eight
rules (L/R for ¬, ∧, ∨, →) add no structural rules; L→, L∨ and R∧ each have a
third premise that combines the other two. Because a base consequence need
not survive added premises, Weakening fails: `p ⇒ q` can hold while
`p, r ⇒ q` does not. Over a base that obeys Containment every classically
valid sequent is derivable; over the base whose only consequences are the
Containment instances, exactly the classically valid ones are.

## What pyNMMS is

[pyNMMS](https://github.com/bradleypallen/pyNMMS) (Bradley P. Allen, MIT
license) is a Python reasoner for NMMS. A base entry is `EXACT` (any added
premise defeats it), `MONOTONE` (it survives any addition) or `GUARDED` (it
survives any addition except named defeaters). This project reads pyNMMS
0.15.1's base format and compares the two on generated cases. pyNMMS differs
from NMMS over the supplied base in one known way: its axiom test also
accepts every sequent whose sides share an atom or a complex sentence, i.e.
it adds Containment to the base. Its verdict over a base B is therefore NMMS
derivability over B plus Containment, not over B (see [Differential test](#differential-test)).

## What is proved

Every theorem below is in namespace `NMMS`. Outside comments and string
literals, no source file contains `sorry`, `admit`, `native_decide`, `extern`,
or `axiom`; each of the 1,599 constants of `Main` and `LeanNmms` depends only
on `propext`, `Classical.choice`, and `Quot.sound`
(`tests/AllConstantsAxioms.lean`). "Derivable" means derivable in the Lean
definition `Derivable` (`LeanNmms/Calculus.lean`), which is the specification:
the chapter's axiom clause and eight rules, with sides read as sets. In the
book `Γ, A` is `Γ ∪ {A}`, so a rule's context may itself contain the principal
sentence; `Derivable` allows that (each rule takes its context explicitly).
Nothing else is built in.

- **The axioms are the base, exactly:** an atomic sequent is derivable if and
  only if it is in the supplied base, `derivable_atomic_iff`. Over the empty
  base nothing is derivable, `emptyBase_underivable` (`LeanNmms/Calculus.lean`).
- **Sides are sets** (order and repetition do not matter): `derivable_congr`
  (`LeanNmms/Calculus.lean`), `derivable_congr_base`, `baseRel_setInvariant`
  (`LeanNmms/Base.lean`).
- **The reasoner is correct.** Over every set-invariant base, the default
  search `fastProve` and the backtracking search `prove` return `true`
  exactly on the derivable sequents: `fastProve_iff`, `prove_iff`; for the
  pyNMMS bases that `nmms-lean` reads, with no hypothesis,
  `reasoner_correct` (`LeanNmms/Decide.lean`). Both take their axioms from the
  base alone (`axiomCheck`, no Containment or other shortcut). Search depth is
  bounded by the connective count, `proveN_stable`. Derivability over a
  pyNMMS base has a `Decidable` instance, evaluated by the kernel in the
  `decide` examples.
- **Invertibility:** every rule is invertible over every set-invariant base,
  in the book's form (any context, the principal sentence possibly in it):
  `invertibility` (statement `Invertibility` in `LeanNmms/Open.lean`; proof in
  `LeanNmms/Invertibility.lean` via `derivable_iff_valid`: a sequent is
  derivable exactly when every leaf of its complete decomposition is in the
  base, with absorption lemma `C_uc` and `S_congr`). So the book's rule
  instances whose context keeps the principal sentence derive nothing more
  than those that remove it (`negL_keep_iff` for L¬).
- **Certificates:** a proof-tree certificate that `check` accepts is a
  derivation over every base (`check_sound`), and every derivable sequent has
  one (`check_complete`; together `certifiable_iff`, `LeanNmms/Certificate.lean`).
  A one-branch "not derivable" certificate that `refute` accepts proves
  non-derivability (`refute_sound`), every underivable sequent has one
  (`refute_complete`, `refutable_iff`), and its length is bounded by the
  connective count (`refute_length`). `findRefute`, which `nmms-lean` runs,
  returns only accepted refutations (`findRefute_sound`) on every underivable
  sequent (`findRefute_complete`), so `"refute_ok"` is `true` exactly on
  underivable sequents (`refuteOk_iff`, `LeanNmms/Refute.lean`).
- **Containment and classical logic** (as theorems about bases that supply
  Containment, never as defaults): in two forms, `BaseRel.Containment` (every
  atom of the atom type) and `BaseRel.ContainmentOn L` (the atoms of a
  language `L`). The `MONOTONE` entries `a |~ a`, one per `a ∈ L`
  (`coEntries L`), give any base the second (`containmentOn_coEntries`,
  `LeanNmms/Base.lean`). Over a base with `ContainmentOn L`, a sentence over
  `L` on both sides makes a sequent derivable (`overlap_derivable_on`,
  `LeanNmms/Containment.lean`) and every classically valid sequent over `L` is
  derivable (`supraclassical_on`); for `B ++ coEntries L`, these are
  `overlap_derivable_coEntries` and `supraclassical_coEntries`. Every
  derivable sequent is classically valid when every base sequent is
  (`classical_sound`); over the base of all Containment instances the
  derivable sequents are exactly the classically valid ones
  (`containmentBase_iff_valid`, `LeanNmms/Classical.lean`).
- **Weakening fails:** `weakening_fails`, with concrete instances
  `pq_exact_derives`, `pq_exact_not_weakened`, `pq_exact_not_weakened_neg`
  for `{p |~ q}`; `pq_monotone_weakened`; `pq_guarded`;
  `empty_base_no_identity`; `excluded_middle_not_derived`;
  `excluded_middle_with_rr` (`LeanNmms/Weakening.lean`).
- **Ordered derivations from initial premises** (a separate calculation, not
  NMMS derivability: NMMS has no Cut, and `Closure` contains its initial
  premises and lets each step use any subset reached so far): `Closure B Γ₀`
  is the set of sentences reachable from `Γ₀` by chained single-conclusion
  NMMS steps over base `B`. `checkDerivation_sound` and
  `checkRefutation_sound` (via `valuation_sound`, `LeanNmms/Classical.lean`)
  are proved in `LeanNmms/Derivation.lean`. `nmms-lean` reports this as
  `"in_closure"`, never as `"derivable"`.
- **Stratified defeasible closure over ground atoms:** an accepted
  certificate's closure is exact (`checkGroundClosure_exact`,
  `checkGroundClosure_sound`, `LeanNmms/Ground.lean`), and accepted
  entitlement rounds end at the least fixpoint (`checkEntitlement_sound`,
  `LeanNmms/Entitlement.lean`). These are separate calculations, not NMMS
  derivability.

## Possibilistic weights

[`LeanNmms/Possibilistic.lean`](LeanNmms/Possibilistic.lean) defines a graded
possibilistic theory *on top of* the book's calculus (leaving `Derivable`
unchanged): each base entry carries an ordinal necessity weight in an abstract
decidable total preorder `Scale` with `0` and `1` (instantiated by exact
rationals `Q01` in `[0, 1]`, refusing floats). The cut `B_t` keeps entries
weighted `t` or higher (for every `t`, including `0`), and `degree? B Γ Δ : Option W`
returns the largest threshold whose cut derives the sequent (`none` if no cut
does, `some 0` if only the full base `B_0` does).

Proved with zero `sorry` and the same three standard axioms: base monotonicity
(`derivable_mono`), antitone cuts (`cut_antitone`, `derivableAt_antitone`),
the **cut theorem** (`cut_theorem`: `degree ≥ t ↔ B_t` derives, for every `t`
including `0`), attained supremum uniqueness (`degree_sup`,
`degree_sup_unique`), decidability (`decidableDegreeGe`), the **weakest-link
rule** (`weakest_link_lower`, `weakest_link_attained`), all-ones lift
(`degree_lift`), and `min` source-holder weight combination (`combine`).

`nmms-lean` supports weighted queries (`"threshold": "n/d"` and
`"degree": true`, with exact `"weight": "n/d"` strings per entry). See
[`docs/possibilistic-weights.md`](docs/possibilistic-weights.md),
[`tests/PossibilisticExamples.lean`](tests/PossibilisticExamples.lean), and
[`tests/test_possibilistic_cli.py`](tests/test_possibilistic_cli.py).

## Checks against the published rules

[`tests/BookRules.lean`](tests/BookRules.lean) separately transcribes the
chapter's atomic axiom and eight rules with unrestricted set contexts and
proves, by induction on the rules, that this reference and `Derivable` derive
exactly the same sequents from the **same supplied base**, connecting both
executable reasoners to that reference without assuming Containment.

[`tests/test_nmms_forward.py`](tests/test_nmms_forward.py) checks the built
executable against an independent forward-chaining implementation of the
published rules over all 16 atomic bases and all 1,024 sequents over
`{p, ¬p, p∧p, p∨p, p→p}`, plus 4,352 selected two-atom cases, requiring an
accepted refutation on every negative verdict.

CI also replays every compiled project module with `leanchecker` and audits
every project declaration's axiom dependencies directly in Lean's checked
environment. Primary sources, rule correspondence, and the remaining human
transcription boundary are documented in
[`docs/nmms-source-correspondence.md`](docs/nmms-source-correspondence.md).

## The decision procedure and `nmms-lean`

`nmms-lean` reads JSON Lines on standard input, answers with `NMMS.fastProve`
(or `NMMS.prove` when `"engine": "backtracking"` is set), and writes one JSON
line per query. `"derivable"` is NMMS derivability from the supplied base and
nothing else. A query has an `id`, a `base` in pyNMMS's
`MaterialBase.to_dict()` form, and `antecedent` and `consequent` as lists of
formula trees: `{"atom": "p"}`, `{"neg": F}`, `{"conj": [F, F]}`,
`{"disj": [F, F]}`, `{"impl": [F, F]}`. The header of `Main.lean` documents
every field of the sequent, weighted, and closure queries.

To include Containment, add a `MONOTONE` entry `a |~ a` for each atom `a`. For
every underivable sequent, `nmms-lean` builds a one-branch refutation and
verifies it with `refute` (`refute_ok`, `refute_len`).

Input validation is strict: `language` (when given) must contain every atom of
the base and query; duplicate pairs and malformed robustness policies are
refused; formula objects must have exactly one key; unpaired UTF-16 surrogates,
repeated JSON keys, and oversized numbers (>100 chars or >2-digit exponents)
are rejected before parsing. `--max-line-bytes` (default 4 MiB) and
`--max-depth` (default 256) bound each line. Because worst-case search is
exponential in three-premise rules, callers should enforce their own timeout.

A further request kind, `"op": "closure"`, checks ordered closure certificates,
recomputing and echoing a canonical SHA-256 `request_hash`.

## Certificates

A derivation certificate is a proof tree: `{"ax": true}` for an axiom leaf
(an atomic sequent in the base), or `{"side": "L"|"R", "principal": F,
"keep": bool, "premises": [C]}` (three premises for `L impl`, `L disj`, and
`R conj`; `keep` defaults to `false`). The checker recomputes every premise
sequent in one pass with no search. Pass it on a query as `"cert"`:

```json
{"id":"c","base":{"language":["p","q"],"consequences":[{"antecedent":["p","q"],"consequent":["q"]}]},"antecedent":[{"conj":[{"atom":"p"},{"atom":"q"}]}],"consequent":[{"atom":"q"}],"cert":{"side":"L","principal":{"conj":[{"atom":"p"},{"atom":"q"}]},"premises":[{"ax":true}]}}
```

The answer has `"cert_ok": true`; an invalid certificate returns `false`.
To verify a certificate in Lean's kernel without trusting the compiled binary
or JSON shell, state it as a Lean term and evaluate `check R c Γ Δ = true` by
`decide` (see `tests/NmmsRules.lean`).

## Differential test

`difftest/difftest.py` compares `nmms-lean` with pyNMMS 0.15.1 (pinned with
wheel hashes in `difftest/requirements.txt`) on randomly generated bases
mixing `EXACT`, `MONOTONE`, and `GUARDED` entries and shuffled/duplicated
sequent sides. Since pyNMMS adds Containment, it checks:
- pyNMMS over `B` (fresh and cached) equals `nmms-lean` over `B + Containment`;
- every derivable pyNMMS trace rebuilds into a certificate accepted by Lean
  over `B + Containment`;
- `nmms-lean` over `B` agrees with `difftest/nmms_reference.py`;
- every Lean non-derivable verdict carries an accepted refutation; and
- rule invertibility holds on both pyNMMS (`B + Containment`) and `nmms-lean` (`B`).

Recorded results (`difftest/summary-*.json`) — 0 disagreements with pyNMMS
(over `B + CO`), 0 disagreements with the reference (over `B`), 0 cache
disagreements, 0 parser mismatches, and 0 Lean errors:

| Summary file | Seed, depth, width | Cases | Derivable over B+CO (pyNMMS) | NMMS-derivable over B | Containment changed verdict | Certificates accepted | Refutations accepted | Invertibility failures (pyNMMS / NMMS) | Lean timeouts |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `summary-main-fast.json` | 20261012, 3, 3 | 5,000 | 2,280 | 723 | 1,557 | 2,280 / 2,280 | 6,997 / 6,997 | 0 / 0 (of 7,377) | 0 |
| `summary-deep-fast.json` | 7, 4, 4 | 2,000 | 1,151 | 263 | 888 | 1,151 / 1,151 | 2,586 / 2,586 | 0 / 0 (of 4,180) | 0 |

## In-Process C99 Runtime (`c/`)

For callers that need low-latency in-process evaluation without spawning a
subprocess, `c/` provides a zero-dependency ISO C99 library (`libnmms.so` /
`libnmms.a`) and a stdlib-only Python `ctypes` wrapper (`c/python/nmms_c.py`).
The C99 library is **not formally verified in Lean**; Lean remains the
machine-checked proof and differential-test oracle, and `tests/test_c_difftest.py`
compares `libnmms.so` against `nmms-lean` across 5,200+ randomized unweighted,
weighted, closure, certificate, and adversarial queries.

### Build and usage

```sh
make -C c all test                # builds c/libnmms.so, c/libnmms.a, c/nmms_test
make -C c WERROR=1 clean all test # strict -Werror build used in CI
```

- **Structured C99 API (`c/nmms.h`):** `nmms_decide` and
  `nmms_decide_weighted_degree` operate directly on C structs with zero JSON
  overhead and return distinct error codes (`NMMS_ERR_INVALID = -1`,
  `NMMS_ERR_OOM = -2`, `NMMS_ERR_LIMIT = -3`).
- **JSONL ABI (`c/nmms.h`) & Python wrapper (`c/python/nmms_c.py`):**
  `nmms_eval_json` and `nmms_eval_batch_jsonl` match `nmms-lean`'s JSON Lines
  wire format. `c/python/nmms_c.py` loads `c/libnmms.so` by default or uses the
  `NMMS_LIB_PATH` environment variable when set.

### In-process resource limits

Because an embedded library shares an address space with its host process, the
C99 runtime enforces hard per-request bounds:

- **4 MiB line limit** (`NMMS_MAX_LINE_BYTES`), matching `nmms-lean`'s default
  `--max-line-bytes`.
- **64 MiB per-request arena cap** (`NMMS_MAX_ARENA_BYTES`), plus small linear
  working vectors bounded by the line and work limits, preventing
  branching-frame explosion from triggering the OS OOM killer.
- **Unified per-request work and proof-step budget**
  (`NMMS_MAX_WORK_UNITS = 20,000,000`, `NMMS_MAX_PROOF_STEPS = 2,000,000`)
  shared across iterative O(1)-stack proof search, all cuts of a weighted
  `"degree": true` query, refutation verification, and closure checks.
- **Deep structured-API validation** (pointers, enum kinds, cycle detection,
  nesting depth `<= 256`, and shared-DAG connective bounds) and worst-case
  $O(n \log n)$ JSON duplicate-key checking.

Differential verification against a built `nmms-lean` binary:

```sh
NMMS_LEAN_EXE=.lake/build/bin/nmms-lean python3 -B -m unittest -v tests.test_c_difftest
```

## Build and test

Pinned toolchain: Lean 4.34.1 (`lean-toolchain`), zero external Lean
dependencies.

```sh
lake build                                        # library and .lake/build/bin/nmms-lean
lake env lean Axioms.lean                         # prints axioms used by main theorems
lake env lean tests/AllConstantsAxioms.lean       # FIXES_AXIOMS_OK (1,599 constants)
lake env lean tests/NmmsRules.lean                # kernel examples of the chapter's rules
lake env lean tests/BookRules.lean                # same-base equivalence to source transcription
lake env lean tests/PossibilisticExamples.lean    # kernel-checked weighted degree examples
lake env leanchecker --verbose LeanNmms Main      # replay all compiled project proofs
lake env lean tests/FixesDerivation.lean          # closure certificate kernel examples
lake env lean tests/FixesGround.lean              # ground/entitlement kernel examples
python3 -I difftest/malformed_test.py             # 41 input-hardening checks
python3 -B -m unittest -v tests.test_fixes_lean
python3 -B -m unittest -v tests.test_nmms_rules
python3 -B -m unittest -v tests.test_nmms_forward
python3 -B -m unittest -v tests.test_possibilistic_cli
```

Differential test against pyNMMS:

```sh
python3 -m venv .venv-diff
.venv-diff/bin/pip install --only-binary :all: --require-hashes -r difftest/requirements.txt
.venv-diff/bin/python -I difftest/difftest.py --cases 500
```

[`.github/workflows/ci.yml`](.github/workflows/ci.yml) runs all build, axiom,
proof-replay, unit, input-hardening, and 500-case differential tests on every
push and pull request.

## Known limits and open questions

- `tests/BookRules.lean` is proved equivalent to `Derivable`, and
  `tests/test_nmms_forward.py` checks executable behavior independently on
  finite cases; checking that the transcription matches the printed book
  rules (pp. 108–111) remains a human review step. Kaplan's two-premise
  system is not covered.
- NMMS takes its axioms strictly from the supplied base; Containment is never
  added implicitly (`coEntries` supplies it explicitly when desired).
- `language`, duplicate-pair, robustness, surrogate, and strict-JSON checks
  live in the unverified JSON shell (`Main.lean`); the shell refuses a few
  malformed robustness values that pyNMMS reads leniently (see `Main.lean`).
- `Closure` is monotone (a step may use any reached subset), so pyNMMS's
  whole-set rounds are not modelled; closure refutation is conservative rather
  than complete.
- Not attempted: failure of Cut as a theorem; proving pyNMMS's memo cache
  equal to uncached search (tested differentially only); a memoizing search.
- **Performance & I/O tradeoffs (intentional for a verified reference oracle):**
  The Lean core represents finite sets as plain `List String` without string
  interning or memoization to keep proofs short and auditable, and `Main.lean`
  reads `stdin` byte-by-byte (`Stream.read 1`) to enforce `--max-line-bytes`
  without deadlocking interactive pipes or introducing C FFI (`extern`). For
  high-throughput workloads, pair a faster certifying engine with this checker.
- Unverified code: `Main.lean` and canonical JSON hashing (`LeanNmms/Wire.lean`,
  tested against Python `hashlib`/`json`).
- No earlier mechanization of NMMS in Lean, Rocq, Isabelle, or Agda was found
  in a non-exhaustive web search at the time of writing.

## Credits

NMMS is due to Ulf Hlobil and Robert B. Brandom, *Reasons for Logic, Logic for
Reasons: Pragmatics, Semantics, and Conceptual Roles* (Routledge, 2025). The
reference implementation and base-robustness policies are Bradley P. Allen's
[pyNMMS](https://github.com/bradleypallen/pyNMMS) (MIT). Pairing a Lean model
with differential testing follows "How We Built Cedar" (FSE 2024). Developed
by Taylor-Made Labs with AI coding assistance (Claude).

## License

Dual-licensed under either [Apache License, Version 2.0](LICENSE-APACHE) or
[MIT License](LICENSE-MIT), at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in this work, as defined in the Apache-2.0 license, shall be
dual licensed as above, without any additional terms or conditions.
