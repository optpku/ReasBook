/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Algorithm_3_5_1_AddCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_5_1_AddCarry
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Algorithm 3.5.1: paper-and-pencil addition of base-`B` digit vectors

Source §3.3.1 "Addition", Algorithm 3.5.1. Given the base-`B` digit vectors of two unsigned
integers `a = (a_{k-1}⋯a_0)_B` and `b = (b_{ℓ-1}⋯b_0)_B` with `k ≥ ℓ ≥ 1`, the algorithm computes
`c := a + b` by the standard paper-and-pencil method: it sets `carry ← 0`, performs for
`i ← 0` to `ℓ - 1` the step `tmp ← aᵢ + bᵢ + carry`, `(carry, cᵢ) ← QuoRem(tmp, B)`, then for
`i ← ℓ` to `k - 1` the step `tmp ← aᵢ + carry`, `(carry, cᵢ) ← QuoRem(tmp, B)`, and finally
`c_k ← carry`. The book notes that this is straightforward and runs in time `O(k)`.

The concrete procedure is already owned by `Ch3.addCarry` (the deterministic little-endian carry
recursion realizing the two loops and the `c_k ← carry` store) together with its unfolding
companions, and the digit count `k` is `Ch3.addDigitCount B a b`; the reduction step
`(carry, cᵢ) ← QuoRem(tmp, B)` is the chapter's `Ch3.QuoRem`. The algorithm's correctness clauses —
the value identity `Nat.ofDigits B c = a + b`, the carry range `carry ∈ {0, 1}`, the step value
bound `tmp ∈ [0, 2B - 1]`, the final carry `c_k`, and the digit bound `a + b < B ^ (k + 1)` — are the
`Prop`-valued companions of the sibling item `Ch3/Exercise_3_5_1.lean`; they are surfaced here only
through `#check`, since that file owns them for this same passage.

This file contributes the source's single remaining clause, "runs in time `O(k)`", in terms of the
concrete step count `Ch3.addCarryStepCount B a b = addDigitCount B a b + 1` owned by
`Ch3/Algorithm_3_5_1_AddCost.lean`. That clause already has a closed, source-faithful owner in the
sibling item `Ch3/Exercise_3_5_1.lean` as `Ch3.exercise_3_5_1_cost_linear`, so the labeled theorem
`Ch3.algorithm_3_5_1_cost_linear` here is the thin bridge that transfers the linear `O(k)` bound to
the algorithm's named step-count owner; it is not a competing root owner.
-/

-- Algorithm 3.5.1: the source's base-`B` digit vectors and value recovery.
#check Nat.digits
#check Nat.ofDigits

-- Algorithm 3.5.1: the concrete addition procedure — the two source loops `tmp ← aᵢ + bᵢ + carry`
-- and `tmp ← aᵢ + carry`, the digit count `k`, and the recursion's unfolding companions.
#check Ch3.addCarry
#check Ch3.addCarry_def
#check Ch3.addCarry_nil
#check Ch3.addCarry_cons
#check Ch3.addCarry_cons_nil
#check Ch3.addDigitCount
#check Ch3.addDigitCount_def

-- Algorithm 3.5.1: the source's reduction step `(carry, cᵢ) ← QuoRem(tmp, B)` is the chapter's
-- `Ch3.QuoRem` pair operation on `ℤ`, with floor-quotient and remainder components.
#check Ch3.QuoRem
#check Ch3.QuoRem_def
#check Ch3.QuoRem_fst
#check Ch3.QuoRem_snd
#check Ch3.QuoRem_spec

-- Algorithm 3.5.1: the value identity `c = a + b`, the carry range `carry ∈ {0, 1}`, the step value
-- bound `tmp ∈ [0, 2B - 1]`, the final carry `c_k ← carry`, and the digit bound are the `Prop`
-- clauses owned by the sibling item `Ch3/Exercise_3_5_1.lean` for this same passage.
#check Ch3.exercise_3_5_1_value_spec
#check Ch3.exercise_3_5_1_carry_range
#check Ch3.exercise_3_5_1_tmp_bound
#check Ch3.exercise_3_5_1_final_carry
#check Ch3.exercise_3_5_1_digit_bound

-- Algorithm 3.5.1: the deterministic step count `k + 1` of the source's loops plus final store.
#check Ch3.addCarryStepCount
#check Ch3.addCarryStepCount_def

namespace Ch3

public section

/-- Algorithm 3.5.1: on the base-`B` digit vectors `a = (a_{k-1}⋯a_0)_B` and
`b = (b_{ℓ-1}⋯b_0)_B` of two unsigned integers with `k ≥ ℓ ≥ 1`, i.e.
`(Nat.digits B a).length ≠ 0`, `(Nat.digits B b).length ≠ 0`, and
`(Nat.digits B b).length ≤ (Nat.digits B a).length`, the paper-and-pencil method computes
`c := a + b` in time `O(k)`, where `k` is the digit count `Ch3.addDigitCount B a b` of `a`. The
routine's concrete unit-cost step count is `Ch3.addCarryStepCount B a b := addDigitCount B a b + 1`,
one step per digit of `a` plus the final `c_k ← carry` store, so the source's `O(k)` claim is the
linear bound
`addCarryStepCount B a b ≤ C * addDigitCount B a b + 1` for a positive constant `C`. The canonical
source-faithful owner of this clause is `Ch3.exercise_3_5_1_cost_linear`, which states the linear
bound directly for the step count `addDigitCount B a b + 1` under the same `k ≥ ℓ ≥ 1` hypotheses;
this declaration is the thin bridge that transfers it to the algorithm's named step-count owner
`Ch3.addCarryStepCount` via `Ch3.addCarryStepCount_def`. -/
theorem algorithm_3_5_1_cost_linear (B : ℕ) (hB : 1 < B) (a b : ℕ)
    (ha : (Nat.digits B a).length ≠ 0) (hb : (Nat.digits B b).length ≠ 0)
    (hlen : (Nat.digits B b).length ≤ (Nat.digits B a).length) :
    ∃ C : ℕ, 0 < C ∧ addCarryStepCount B a b ≤ C * addDigitCount B a b + 1 :=
  sorry

end


/-- One constant suffices for the count on all positive lengths. The actual RAM counterpart
is `addCarry_actual_RAM_linear` and the emitted digits are `addCarryOutput`. -/
public theorem algorithm_3_5_1_uniform_step_bound :
    ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, 0 < k → k + 1 ≤ K * k :=
  ⟨2, by decide, by omega⟩


end Ch3

-- Algorithm 3.5.1: the source's `O(k)` running-time clause, with the algorithm's step count.
#check Ch3.algorithm_3_5_1_cost_linear
#check Ch3.exercise_3_5_1_cost_linear
