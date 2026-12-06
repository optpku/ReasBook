/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Definition_15_5_2

/-!
# Definition 15.5.1: setup facts for the quadratic-sieve data

Reusable order and evaluation facts for the sieve center `ñ := ⌊√n⌋` and the sieve
polynomial `F := (X + ñ)^2 - n ∈ ℤ[X]` owned by `Ch15.Definition_15_5_2`.
-/

open Polynomial

public section

namespace QuadraticSieve

/-- The sieve center satisfies `ñ^2 ≤ n`: `⌊√n⌋` is a lower square-root approximation. -/
theorem nTilde_sq_le_int (n : ℕ) : nTilde n ^ 2 ≤ (n : ℤ) :=
  sorry

/-- The sieve center satisfies `n < (ñ + 1)^2`: `⌊√n⌋` is the greatest such integer. -/
theorem nTilde_succ_sq_gt (n : ℕ) : (n : ℤ) < (nTilde n + 1) ^ 2 :=
  sorry

/-- Evaluation rule in the real-floor presentation: `F(s) = (s + ⌊√n⌋)^2 - n`. -/
theorem polynomial_apply_floor (n s : ℕ) :
    (polynomial n).eval (s : ℤ) = ((s : ℤ) + ⌊Real.sqrt n⌋) ^ 2 - (n : ℤ) :=
  sorry

end QuadraticSieve

end
