/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_4

/-!
# Remark 18.1.3 (Shoup, §18.1): linearly generated sequences have a generating polynomial

For a sequence `Ψ : ℕ → V` in an `F`-vector space, `Ψ` is linearly generated
(`LinearlyGenerated.IsLinearlyGenerated F Ψ`, Definition 18.1.1) if and only if there is a
non-zero polynomial `g ∈ F[X]` satisfying the generating-polynomial condition (18.1),
`(Xⁱ g) ⋆ Ψ = 0` for all `i ≥ 0`, i.e. `GeneratingPolynomial.IsGeneratingPolynomialOfSequence Ψ g`.

The forward direction recovers the non-zero generator from a recurrence via
`Xᵏ - ∑ⱼ cⱼ Xʲ`; the reverse direction is the existing statement of Remark 18.1.4.
-/

public section

open Polynomial

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- **Remark 18.1.3**. A sequence `Ψ : ℕ → V` is linearly generated over `F` if and only if there
exists a non-zero polynomial `g` that is a generating polynomial for `Ψ`, i.e. `g ≠ 0` and
`g ∈ G(Ψ)` where `G(Ψ)` is the annihilating ideal of the shift (condition (18.1)). -/
theorem isLinearlyGenerated_iff_exists_ne_zero_isGeneratingPolynomialOfSequence (Ψ : ℕ → V) :
    LinearlyGenerated.IsLinearlyGenerated F Ψ ↔
      ∃ g : F[X], g ≠ 0 ∧ IsGeneratingPolynomialOfSequence Ψ g :=
  sorry

/-- A linearly generated sequence `Ψ` admits a non-zero generating polynomial for the shift;
concretely `X ^ k - ∑ j : Fin k, C (c j) * X ^ (j : ℕ)` for a recurrence of order `k` with
coefficients `c`. -/
theorem isGeneratingPolynomialOfSequence_of_isLinearlyGenerated (Ψ : ℕ → V)
    (hΨ : LinearlyGenerated.IsLinearlyGenerated F Ψ) :
    ∃ g : F[X], g ≠ 0 ∧ IsGeneratingPolynomialOfSequence Ψ g :=
  sorry

end GeneratingPolynomial

end
