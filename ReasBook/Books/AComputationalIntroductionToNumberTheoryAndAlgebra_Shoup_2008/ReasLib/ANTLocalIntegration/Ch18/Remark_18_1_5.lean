/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_2
@[expose] public section
open Polynomial
namespace GeneratingPolynomial
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Generating polynomials are the multiples of the specified vector's monic generator. -/
theorem exists_mul_smul_annIdealGenerator
    (σ : Module.End F (ℕ → V)) (Ψ : ℕ → V) (g : F[X])
    (hg : IsGeneratingPolynomial σ Ψ g) :
    ∃ s : F[X], g = s • ANTLocal.Ch18.vectorMinpoly σ Ψ := by sorry

theorem isGeneratingPolynomial_zero (σ : Module.End F (ℕ → V)) (Ψ : ℕ → V) :
    IsGeneratingPolynomial σ Ψ (0 : F[X]) :=
  zero_isGeneratingPolynomial σ Ψ
end GeneratingPolynomial
