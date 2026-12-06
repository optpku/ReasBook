/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Notation_18_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP

/-!
# Exercise 18.1.2 (Shoup, Exercise 18.2)

Let `Ψ : ℕ → V` be a sequence in an `F`-vector space with non-zero minimal polynomial `φ`, and let
`⋆` be the coefficient pairing `GeneratingPolynomial.star`.

* (1) If `φ ∣ g - h`, then `g ⋆ Ψ = h ⋆ Ψ`.
* (2) With `m = φ.natDegree`, if `(Xⁱ g) ⋆ Ψ = 0` for `i = 0, …, m - 1`, then `g` is a
  generating polynomial for `Ψ`, i.e. `IsGeneratingPolynomialOfSequence Ψ g`.
-/

public section

open Polynomial
open scoped GeneratingPolynomial

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- **Exercise 18.1.2 (1)** (Shoup, Exercise 18.2). Let `Ψ` be a sequence with minimal polynomial
`φ`. If `g ≡ h (mod φ)`, i.e. `φ ∣ g - h`, then `g ⋆ Ψ = h ⋆ Ψ`. -/
theorem star_eq_star_of_mod_minimalPoly {Ψ : ℕ → V} {φ : F[X]} (hφ : IsMinimalPolynomial Ψ φ)
    {g h : F[X]} (hcong : φ ∣ g - h) : star g Ψ = star h Ψ :=
  sorry

/-- **Exercise 18.1.2 (2)** (Shoup, Exercise 18.2). Let `φ ≠ 0` be the minimal polynomial of `Ψ`
and `m = φ.natDegree`. If `(Xⁱ g) ⋆ Ψ = 0` for all `i = 0, …, m - 1`, then `g` is a generating
polynomial for `Ψ`. -/
theorem isGeneratingPolynomialOfSequence_of_shift_lt_natDegree {Ψ : ℕ → V} {φ g : F[X]}
    (hφ : IsMinimalPolynomial Ψ φ) (hφ0 : φ ≠ 0)
    (h : ∀ i < φ.natDegree, star ((X : F[X]) ^ i * g) Ψ = 0) :
    IsGeneratingPolynomialOfSequence Ψ g :=
  sorry

end GeneratingPolynomial

end
