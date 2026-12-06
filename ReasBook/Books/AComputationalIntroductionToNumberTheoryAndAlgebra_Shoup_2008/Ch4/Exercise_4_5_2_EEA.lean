/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_7_2_ErrorTerm
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_10_3_Thue
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.NatAbs

/-!
# Effective Thue's lemma: the strict-crossing selection rule of the EEA table

Source (Shoup, Theorem 4.7, §4.5 "An effective version of Fermat's two squares theorem"): with
`0 ≤ b < n` and `0 < r* ≤ n < r* · t*`, run the extended Euclidean algorithm on input `(n, b)`,
producing the table `EEA(n, b) = {(r i, s i, t i)}` with remainders `r 0 = n > r 1 = b > r 2 > ⋯`.
Let `j` be the *first* remainder in this sequence that falls below `r*`, i.e. the smallest index
with `r j < r*`. Then `r := r j` and `t := t j` satisfy Theorem 4.7: `r ≡ b · t (mod n)`,
`0 ≤ r < r*`,
and `0 < |t| < t*`.

The EEA table itself is already owned by `ReconstructionState`
(`Ch4.Exercise_4_7_2_ErrorTerm`). This module owns the *selection rule* the source reads off that
table: the strict-crossing predicate
`CrossingIndex`, its unfolding and the two projection lemmas isolating the "below `r*`" and the
"first such index" clauses, the totality of the rule (an index always exists, because
`r 0 = n ≥ r* > 0`), and the bridge `byProducts_crossing` tying the read-off triple of the
existing `byProducts` owner to the crossing index. `CrossingIndex` is the strict sibling of the
project's
push-down rule `RationalReconstruction.IsThreshold` (Theorem 4.9); the two differ by an index shift
and must not be conflated.

Only the `Prop`-valued assertions are deferred with `sorry`; no new data is introduced.
-/

public section

namespace Int

variable {n b : ℕ}

/-- The source's selection rule of Theorem 4.7 on the EEA table `S` for input `(n, b)`: the index
`j` is the *first* remainder that falls below the threshold `r*`, i.e. the smallest index with
`S.r j < r*`. Both clauses of the source's "first … that falls below `r*`" are kept: the strict
crossing condition `S.r j < r*` and the minimality `∀ m, S.r m < r* → j ≤ m`. This is the
strict sibling of `RationalReconstruction.IsThreshold` (the push-down rule `r j ≤ r*` of
Theorem 4.9). -/
def CrossingIndex (S : ReconstructionState n b) (rStar : ℤ) (j : ℕ) : Prop :=
  S.r j < rStar ∧ ∀ m, S.r m < rStar → j ≤ m

/-- Unfolding of `CrossingIndex`: `j` is a crossing index for `r*` exactly when `S.r j < r*` and no
smaller index crosses the threshold. Companion so that downstream statements never have to unfold
the definition by hand. -/
theorem crossingIndex_iff (S : ReconstructionState n b) (rStar : ℤ) (j : ℕ) :
    CrossingIndex S rStar j ↔ S.r j < rStar ∧ ∀ m, S.r m < rStar → j ≤ m :=
  Iff.rfl

/-- First clause of `CrossingIndex`: at a crossing index the remainder `r j` is strictly below the
threshold `r*` (the source's "falls below `r*`"). -/
theorem crossingIndex_threshold_lt (S : ReconstructionState n b) {rStar : ℤ} {j : ℕ}
    (hj : CrossingIndex S rStar j) :
    S.r j < rStar :=
  sorry

/-- Second clause of `CrossingIndex` (minimality / "first"): at a crossing index, every index whose
remainder falls below `r*` is at least `j`. This is the source's reading "the first remainder in
this sequence that falls below `r*`" and is not weakened to a bare existence statement. -/
theorem crossingIndex_minimal (S : ReconstructionState n b) {rStar : ℤ} {j : ℕ}
    (hj : CrossingIndex S rStar j) :
    ∀ m, S.r m < rStar → j ≤ m :=
  sorry

/-- Totality of the crossing rule: for `0 < r*` and `r* ≤ n` a crossing index always exists, so
the selection the source prescribes is well defined. The source's argument is that
`r 0 = n ≥ r*` while some remainder is below `r*` (e.g. the final EEA remainder
`r (λ+1) = 0`); the maximal element of the set of non-crossing indices is the crossing index. -/
theorem exists_for_crossingIndex (S : ReconstructionState n b) (hS : S.IsSourceTrace)
    {rStar : ℤ}
    (hr : 0 < rStar) (hn : rStar ≤ (n : ℤ)) :
    ∃ j, CrossingIndex S rStar j :=
  sorry

/-- Bridge from the crossing index to the read-off by-products of
`RationalReconstruction.byProducts`: at a crossing index `j` the triple read off the table
`EEA(n, b)` is `(r j, s j, t j)`. This exposes
the source's `r := r j`, `s := s j`, `t := t j` through the existing `byProducts` owner, so the main
read-off statement can be phrased in terms of that canonical data. -/
theorem byProducts_crossing (S : ReconstructionState n b) {rStar : ℤ} {j : ℕ}
    (hj : CrossingIndex S rStar j) :
    RationalReconstruction.byProducts S j = (S.r j, S.s j, S.t j) :=
  sorry

end Int

end
