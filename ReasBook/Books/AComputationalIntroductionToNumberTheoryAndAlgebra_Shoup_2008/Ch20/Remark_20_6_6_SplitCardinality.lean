/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_9_SplitCount
public import Mathlib.Data.Finset.Card

/-!
# The split-reachability invariant of Remark 20.6.6

Reusable foundation for `Ch20/Remark_20_6_6.lean` (source Remark 20.6.6, §20.5, Stage 2
"Splitting with a basis for `B`" of Berlekamp's algorithm). The quick-and-dirty analysis counts
nontrivial splits: the partial factorization `H` starts as `{f}` with `|H| = 1`, the loop runs
while `|H| < r`, and each nontrivial split replaces one block by two, so a terminal `H` is reached
after exactly `r - 1` nontrivial splits.

This module owns the reachability relation of the current factor set under the loop's one-block
replacement step (`SplitStep` / `SplitReachable`) and its cardinality consequences:

* `splitIncrementCount H₀ H n` is the source's count of nontrivial splits: `n` one-block
  replacements carry the initial partial factorization `H₀` to `H`;
* `card_eq_card_of_incrementCount` is the telescoping invariant `|H| = |H₀| + n`;
* `splitIncrementCount_add_one` turns a split count `r - 1` into `r` blocks together with the
  initial block.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F] [DecidableEq F]
variable {f : F[X]}

/-- One nontrivial split of the partial factorization, the source's "a nontrivial split replaces
one block by two": the block `h ∈ H` is removed and the two distinct blocks `a ⊔ a'` (the monic
gcd and its complement `h / d` of the split) are added. -/
inductive SplitStep : Finset F[X] → Finset F[X] → Prop where
  /-- The source's split case `H ← (H \ {h}) ∪ {d, h / d}` for one block `h ∈ H`. -/
  | split {H : Finset F[X]} {h a a' : F[X]} (hh : h ∈ H) (hne : a ≠ a')
      (hout : a ∉ H.erase h) (hout' : a' ∉ H.erase h) :
      SplitStep H (insert a (insert a' (H.erase h)))

/-- Reachability of the current partial factorization by nontrivial splits, together with the
source's count of those splits: `splitIncrementCount H₀ H n` holds when `n` one-block
replacements carry `H₀` (the initial `{f}`) to `H`. -/
inductive splitIncrementCount : Finset F[X] → Finset F[X] → ℕ → Prop where
  /-- The empty count: no splits have been performed yet. -/
  | refl (H : Finset F[X]) : splitIncrementCount H H 0
  /-- One further nontrivial split of a reachable factor set: `|H|` increases by one. -/
  | step {H₀ H H' : Finset F[X]} {n : ℕ} (hrun : splitIncrementCount H₀ H n)
      (hstep : SplitStep H H') : splitIncrementCount H₀ H' (n + 1)

/-- The telescoping invariant of the split count: the initial partial factorization carries one
block, and `n` nontrivial splits add one block each, so a factor set reached by `n` nontrivial
splits from `H₀` has `|H| = |H₀| + n`. -/
theorem card_eq_card_of_incrementCount {H₀ H : Finset F[X]} {n : ℕ}
    (hrun : splitIncrementCount H₀ H n) :
    H.card = H₀.card + n :=
  sorry

/-- Remark 20.6.6 (counting form): the `r - 1` nontrivial splits of Stage 2, starting from the
initial block `{f}` with `|{f}| = 1`, give `r` blocks, i.e. `splitStepCount r + 1 = r` for
`1 ≤ r`. -/
theorem splitIncrementCount_add_one {r : ℕ} (hr : 1 ≤ r) :
    splitStepCount r + 1 = r :=
  splitStepCount_add_one (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)

/-- The source-side convergence wrapper: a partial factorization reached from `{f}` by
`splitStepCount r` nontrivial splits and stopped at `|H| = r` has exactly `r` blocks, i.e.
`|H| = splitStepCount r + 1`. The split count is a genuine hypothesis: `Stopped H r` alone does
not relate `H` to the initial set. -/
theorem splitCard_eq_of_stopped {r : ℕ} (hr : 1 ≤ r) {H : Finset F[X]}
    (hreach : splitIncrementCount (initialCarrier f) H (splitStepCount r))
    (hstop : Stopped H r) :
    H.card = splitStepCount r + 1 :=
  sorry

end EdFComplexity

end
