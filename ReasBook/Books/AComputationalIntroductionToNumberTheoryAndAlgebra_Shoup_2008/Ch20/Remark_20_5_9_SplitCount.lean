/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_6_EDFBound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_5_EdF

/-!
# The split count of Algorithm EDF (Remark 20.5.9)

The quick-and-dirty analysis of Algorithm EDF (§20.4.2) counts the nontrivial splits: the
partial factorization `H` starts as `{f}` with `|H| = 1`, the loop runs while `|H| < r`, and it
stops once `|H| = r`, where `r := ℓ / k`. Every successful split replaces one block by two, so
exactly `r - 1` nontrivial splits are performed.

This module owns the reusable counting primitives: the split counter `splitStepCount`, its
algebraic companions, the single-`h` cardinality step `splitFactor_card_of_ne`, and the
initial/stopped block-count comparison. The source-facing labeled entry lives in
`Ch20/Remark_20_5_9.lean`.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

/-- The number of nontrivial splits needed to pass from the initial partial factorization
`H = {f}` with `|H| = 1` to a stopped one with `|H| = r`: the count `r - 1` of Remark 20.5.9. -/
def splitStepCount (r : ℕ) : ℕ :=
  r - 1

/-- Defining formula for the split counter: `splitStepCount r = r - 1`. -/
theorem splitStepCount_def (r : ℕ) :
    splitStepCount r = r - 1 :=
  sorry

/-- The existing `Remark 20.5.6` split count `splitCount` coincides with the split counter
`splitStepCount`. -/
theorem splitCount_eq_splitStepCount (r : ℕ) :
    splitCount r = splitStepCount r :=
  sorry

/-- Telescoping reading of the split counter: for `r > 0` one has
`splitStepCount r + 1 = r`, i.e. the `r - 1` splits together with the initial block give the
`r` final blocks. -/
theorem splitStepCount_add_one {r : ℕ} (hr : 0 < r) :
    splitStepCount r + 1 = r :=
  sorry

variable {F : Type u} [Field F] [DecidableEq F]

/-- A nontrivial single-`h` split (neither `d = 1` nor `d = h` for `d := gcdPolynomial rep h`)
of a nonzero `h` replaces the one block `{h}` by the two distinct blocks `{d, h / d}` and removes
`h` itself: the replacement set has one more block than the singleton it replaces. -/
theorem splitFactor_card_of_ne (rep h : F[X])
    (hh : h ≠ 0)
    (hd : gcdPolynomial rep h ≠ 1 ∧ gcdPolynomial rep h ≠ h) :
    (splitFactor rep h).card = ({h} : Finset F[X]).card + 1 ∧ h ∉ splitFactor rep h :=
  sorry

/-- A nontrivial split never keeps the old block for itself. -/
theorem not_mem_splitFactor_of_ne (rep h : F[X])
    (hh : h ≠ 0)
    (hd : gcdPolynomial rep h ≠ 1 ∧ gcdPolynomial rep h ≠ h) :
    h ∉ splitFactor rep h :=
  (splitFactor_card_of_ne rep h hh hd).2

/-- Counting form of a nontrivial single-`h` split: replacing the one block `{h}` (for nonzero
`h`) by the two blocks `{d, h / d}` raises the block count by one. -/
theorem splitFactor_card_singleton_of_ne (rep h : F[X])
    (hh : h ≠ 0)
    (hd : gcdPolynomial rep h ≠ 1 ∧ gcdPolynomial rep h ≠ h) :
    (splitFactor rep h).card = ({(h : F[X])} : Finset F[X]).card + 1 :=
  (splitFactor_card_of_ne rep h hh hd).1

/-- Block-count growth: starting from the initial factorization `{f}` with one block
(`initialCarrier_card`) and stopping at the threshold `r`, the loop has added `r - 1` blocks. -/
theorem initial_card_le_stopped_card (f : F[X]) {H : Finset F[X]} {r : ℕ}
    (hr : 0 < r) (hstop : Stopped H r) :
    (initialCarrier f).card ≤ H.card :=
  sorry

end EdFComplexity

end
