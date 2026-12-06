/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Exercise_7_6_18_Quotient

/-!
# Exercise 7.6.18: the polynomial quotient by `Xᵢ - xᵢ` is the coefficient ring

Shoup, §7.4: for a commutative ring `R` and `x₁, …, xₙ ∈ R`, the rings `R` and
`R[X₁, …, Xₙ] / (X₁ - x₁, …, Xₙ - xₙ)` are isomorphic.

The concrete equivalence, its kernel and surjectivity facts, and its computation laws live in the
reusable core module `Ch7.Exercise_7_6_18_Quotient`, under `Ch7.MvPolynomialQuotient`. This file
retains the source-facing statement for `R[X₁, …, Xₙ]`, i.e. `MvPolynomial (Fin n) R`.
-/

public section

universe u

open Ch7.MvPolynomialQuotient

namespace Ch7

variable {R : Type u} [CommRing R]

/-- Exercise 7.6.18. For a ring `R` and elements `x₁, …, xₙ ∈ R`, the rings `R` and
`R[X₁, …, Xₙ] / (X₁ - x₁, …, Xₙ - xₙ)` are isomorphic: there is a ring equivalence sending the
class of `X i` to `x i` and, inversely, `r` to the class of `C r`. The witnessing equivalence is
`Ch7.MvPolynomialQuotient.eval₂Hom x`. -/
theorem exercise_7_6_18 {n : ℕ} (x : Fin n → R) :
    ∃ e : MvPolynomial (Fin n) R ⧸ ideal x ≃+* R,
      (∀ i : Fin n, e (Ideal.Quotient.mk (ideal x) (MvPolynomial.X i)) = x i) ∧
      (∀ r : R, e.symm r = Ideal.Quotient.mk (ideal x) (MvPolynomial.C r)) :=
  sorry

end Ch7

end
