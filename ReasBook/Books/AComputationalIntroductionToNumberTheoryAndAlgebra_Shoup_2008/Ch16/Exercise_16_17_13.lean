/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Analysis.Complex.GaussianNorm

/-!
# Exercise 16.17.13: basic inequalities for complex numbers

Shoup, Exercise 16.17.13.  For `α, β ∈ ℂ` we prove multiplicativity and the triangle
inequality for the absolute value `‖·‖`, the estimate
`N (α + β) ≤ 2 (N α + N β)` for the squared norm `N z = Complex.normSq z`, and the
bound `M α ≤ ‖α‖ ≤ √2 · M α` for the coordinate height
`M z = ReasLib.Complex.coordHeight z = max |z.re| |z.im|`.
-/

/- Exercise 16.17.13 (1): for all `α β : ℂ`, `‖α * β‖ = ‖α‖ * ‖β‖`. -/
#check (norm_mul : ∀ α β : ℂ, ‖α * β‖ = ‖α‖ * ‖β‖)

/- Exercise 16.17.13 (2): for all `α β : ℂ`, `‖α + β‖ ≤ ‖α‖ + ‖β‖`. -/
#check (norm_add_le : ∀ α β : ℂ, ‖α + β‖ ≤ ‖α‖ + ‖β‖)

/- Exercise 16.17.13 (3): for all `α β : ℂ`,
`N (α + β) ≤ 2 (N α + N β)`, where `N z = Complex.normSq z`. -/
#check (ReasLib.Complex.normSq_add_le_two_mul : ∀ α β : ℂ,
  Complex.normSq (α + β) ≤ 2 * (Complex.normSq α + Complex.normSq β))

/- Exercise 16.17.13 (4): for all `α : ℂ`, the coordinate height
`M α = ReasLib.Complex.coordHeight α` satisfies `M α ≤ ‖α‖`. -/
#check (ReasLib.Complex.coordHeight_le_norm :
  ∀ α : ℂ, ReasLib.Complex.coordHeight α ≤ ‖α‖)

/- Exercise 16.17.13 (5): for all `α : ℂ`,
`‖α‖ ≤ √2 · M α` with `M α = ReasLib.Complex.coordHeight α`. -/
#check (ReasLib.Complex.norm_le_sqrt_two_mul_coordHeight :
  ∀ α : ℂ, ‖α‖ ≤ Real.sqrt 2 * ReasLib.Complex.coordHeight α)
