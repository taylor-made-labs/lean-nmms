# Possibilistic Weights (`LeanNmms.Possibilistic`)

[`LeanNmms/Possibilistic.lean`](../LeanNmms/Possibilistic.lean) defines a
graded possibilistic extension **on top of** Hlobil & Brandom's NMMS calculus
(`LeanNmms/Calculus.lean`). The unweighted calculus `Derivable` is untouched;
every weighted definition reduces to `Derivable` over an α-cut of a weighted
base.

## Design

- **Ordinal scale (`Scale W`):** Possibilistic logic uses only order
  comparisons, `min`, and `max` — never floating-point arithmetic. `Scale W` is
  an abstract decidable total preorder with least element `zero` and greatest
  element `one`. `Q01` (exact rationals `n/d` in `[0, 1]`) is the executable
  instance; floats are rejected everywhere. Because antisymmetry is not assumed
  (e.g., `1/2` and `2/4` compare equal both ways), degrees are unique up to
  mutual `≤` (`degree_sup_unique`).
- **`Option W` degree and threshold `0`:** The cut `B_t` keeps entries weighted
  `t` or more, for every `t` including `0` (`cut_zero`: `B_0` is the whole
  base). Because `B_0` does not derive every sequent, `degree? B Γ Δ` returns
  `Option W`: `none` means no cut (not even `B_0`) derives the sequent, whereas
  `some 0` means only `B_0` derives it.
- **Weakest-link semantics over selections:** Because NMMS has no Cut/chaining,
  weakest-link is stated directly over deriving subsets of base entries.
- **Source-holder combination (`combine`):** Combining a holder's weight with a
  source's self-reported certainty uses `min` — idempotent, bounded by both
  inputs, and satisfying `combine w 1 = w`.

## Machine-Checked Theorems (`namespace NMMS.Possibilistic`)

All theorems compile with zero `sorry` and depend only on `propext`,
`Classical.choice`, and `Quot.sound`:

| Theorem | Statement |
|---|---|
| `derivable_mono`, `baseRel_mono`, `derivable_of_subset` | Unweighted `Derivable` is monotone in the base |
| `cut_zero`, `cut_antitone`, `cut_subset` | `B_0` is the whole base; cuts shrink as `t` rises |
| `derivableAt_iff` | `fastProve` over `cut B t` is sound and complete at every threshold |
| `derivableAt_antitone`, `derivableAt_zero_iff` | Derivability is antitone in `t`; `t = 0` matches unweighted derivability |
| `cut_theorem` | `DegreeGe B t Γ Δ ↔ DerivableAt B t Γ Δ`, for every `t` including `0` |
| `degree_none_iff`, `degree_sup`, `degree_sup_unique` | `none` iff `B_0` fails; `degree?` is the attained supremum, unique up to preorder equivalence |
| `degree_mono_base`, `decidableDegreeGe` | Adding entries never lowers a degree; `DegreeGe` is decidable |
| `weakest_link_lower`, `weakest_link_attained` | `degree?` equals the maximum over deriving entry selections of their least weight |
| `lift_entries`, `cut_lift`, `derivableAt_lift`, `degree_lift` | When all entries have weight `1`, `degree?` is `some 1` iff unweighted-derivable |
| `combine_le_holder`, `combine_le_source`, `combine_one`, `weight_bounds` | Properties of `min` weight combination on `[0, 1]` |

## CLI Weighted Queries (`nmms-lean`)

Each consequence entry in a weighted query carries `"weight"` as an exact ASCII
string matching `[0-9]{1,40}(/[0-9]{1,40})?` representing a rational in
`[0, 1]` (JSON numbers and floats are refused).

- **Threshold query (`"threshold": "n/d"`):** evaluates the sequent over the
  cut `B_{n/d}` and returns the standard derivability/certificate/refutation
  fields plus `"threshold"`.
- **Degree query (`"degree": true`):** computes `degree?` directly in Lean and
  returns `{"id": ..., "degree": "n/d" | null}`.

Supplying weights without `threshold`/`degree`, combining both `threshold` and
`degree`, missing a weight on any entry, weights above `1`, denominator `0`, or
over-long digit strings are rejected with `{"error": ...}`.

## Verification

```sh
lake env lean tests/PossibilisticExamples.lean
python3 -B -m unittest -v tests.test_possibilistic_cli
```
