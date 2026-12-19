/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Analysis.Complex.Basic

public section

/-!
# Coordinatewise products of one-variable arithmetic functions

For a multiplier `g : ArithmeticFunction ℂ`, the tuple function
`(n₁, …, nᵣ) ↦ g n₁ ⋯ g nᵣ` collects one factor per coordinate.
-/

namespace MultiplicativeTuple

open scoped ArithmeticFunction

/-- The `r`-variable function `(n₁, …, nᵣ) ↦ g n₁ ⋯ g nᵣ` obtained from a
one-variable arithmetic function `g`. -/
@[expose] public def prodOfFactor (r : ℕ) (g : ArithmeticFunction ℂ) : (Fin r → ℕ) → ℂ :=
  fun n ↦ ∏ i : Fin r, g (n i)

/-- Evaluation of `prodOfFactor` on a tuple. -/
public theorem prodOfFactor_apply (r : ℕ) (g : ArithmeticFunction ℂ) (n : Fin r → ℕ) :
    prodOfFactor r g n = ∏ i : Fin r, g (n i) := rfl

end MultiplicativeTuple
