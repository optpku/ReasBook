/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_1_1_Multiplicative

public section

/-!
# A standard delta tuple function

The concrete `r`-variable function that is `1` at `(1, …, 1)` and `0` elsewhere,
used as a test case for the multiplicative-tuple API.
-/

namespace MultiplicativeTuple

/-- The `r`-variable delta function at `(1, …, 1)`: `1` there and `0` elsewhere. -/
@[expose] public def deltaTuple (r : ℕ) : (Fin r → ℕ) → ℂ :=
  fun n ↦ if n = tupleOne r then 1 else 0

/-- Evaluation of `deltaTuple`. -/
@[simp] public theorem deltaTuple_apply (r : ℕ) (n : Fin r → ℕ) :
    deltaTuple r n = if n = tupleOne r then 1 else 0 := rfl

/-- The delta tuple function is multiplicative in the sense of
Definition 2.1.1 for the source domain `1 ≤ r`. -/
public theorem deltaTuple_isMultiplicative {r : ℕ} (hr : 1 ≤ r) :
    IsMultiplicative (deltaTuple r)  := by
  refine ⟨⟨tupleOne r, by simp [PositiveTuple], by simp [deltaTuple]⟩, ?_⟩
  intro m n hm hn hc
  have hmul : coordinatewiseMul m n = tupleOne r ↔ m = tupleOne r ∧ n = tupleOne r := by
    constructor
    · intro h
      constructor
      · ext i
        exact Nat.eq_one_of_mul_eq_one_right (congrFun h i)
      · ext i
        exact Nat.eq_one_of_mul_eq_one_left (congrFun h i)
    · rintro ⟨rfl, rfl⟩
      ext i
      simp
  simp only [deltaTuple_apply]
  simp only [hmul]
  by_cases h₁ : m = tupleOne r <;> by_cases h₂ : n = tupleOne r <;>
    simp [h₁, h₂]

end MultiplicativeTuple
