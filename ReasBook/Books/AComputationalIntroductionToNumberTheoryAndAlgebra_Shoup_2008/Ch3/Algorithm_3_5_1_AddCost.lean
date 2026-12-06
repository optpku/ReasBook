/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_5_1_AddCarry

/-!
# Cost data for the paper-and-pencil addition algorithm of §3.3.1

Reusable foundation for `Ch3/Algorithm_3_5_1.lean` (source Algorithm 3.5.1, §3.3.1 Addition).
Algorithm 3.5.1 adds the base-`B` digit vectors `a = (a_{k-1}⋯a_0)_B` of `k` digits and
`b = (b_{ℓ-1}⋯b_0)_B` of `ℓ ≤ k` digits by the standard paper-and-pencil method — `carry ← 0`, then
the loop `tmp ← aᵢ + bᵢ + carry`, `(carry, cᵢ) ← QuoRem(tmp, B)` for `i ← 0` to `ℓ - 1`, then
`tmp ← aᵢ + carry`, `(carry, cᵢ) ← QuoRem(tmp, B)` for `i ← ℓ` to `k - 1`, and finally
`c_k ← carry`. The book states that this "is straightforward and runs in time `O(k)`".

The concrete algorithm is the existing chapter owner `Ch3.addCarry` (in
`Ch3/Exercise_3_5_1_AddCarry.lean`), and the digit count `k` is `Ch3.addDigitCount B a b`. The one
piece this module adds is the deterministic step count of the source's two loops followed by the
single final store `c_k ← carry`: one unit-cost step per digit of `a`, i.e. `k` loop steps, plus the
final store, giving `k + 1`. The owner `Ch3.addCarryStepCount B a b = addDigitCount B a b + 1` is a
plain computable `ℕ`-valued function: it carries no proof obligation and no `Classical.choice`, and
is the quantity that the source's `O(k)` estimate bounds.

Everything in this module is concrete non-`Prop` data together with its `Prop`-valued unfolding
companion; the digit vectors are mathlib's `Nat.digits`/`Nat.ofDigits` and the reduction step is the
chapter's `Ch3.QuoRem`, neither of which is redefined here.
-/

public section

namespace Ch3

/-- The number of unit-cost steps performed by Algorithm 3.5.1 on the digit vectors of `a` and `b`:
one step per base-`B` digit of `a` (the two source loops together visit each digit index
`i = 0, …, k - 1` exactly once), followed by the source's final store `c_k ← carry`. With `k` the
digit count `Ch3.addDigitCount B a b` of `a`, this is `k + 1`, the count whose growth is the
source's running time `O(k)`. -/
def addCarryStepCount (B a b : ℕ) : ℕ :=
  addDigitCount B a b + 1

/-- Defining equation of the Algorithm 3.5.1 step count: `addCarryStepCount B a b` is one unit-cost
step per digit of `a`, i.e. `addDigitCount B a b`, plus the source's final `c_k ← carry` store, i.e.
`+ 1`. This is the projection normal form downstream running-time claims rewrite with. -/
theorem addCarryStepCount_def (B a b : ℕ) :
    addCarryStepCount B a b = addDigitCount B a b + 1 :=
  sorry

end Ch3

end
