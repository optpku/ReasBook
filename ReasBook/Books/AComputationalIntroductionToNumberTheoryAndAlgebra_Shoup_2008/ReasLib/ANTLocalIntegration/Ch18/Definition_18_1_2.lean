/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_2_Annihilating
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_7
@[expose] public section
open Polynomial
namespace GeneratingPolynomial
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The polynomial must annihilate the given sequence under the shift action. -/
def IsGeneratingPolynomial (σ : Module.End F (ℕ → V)) (Ψ : ℕ → V) (g : F[X]) : Prop :=
  (aeval σ g) Ψ = 0

theorem isGeneratingPolynomial_def (σ : Module.End F (ℕ → V)) (Ψ : ℕ → V) (g : F[X]) :
    IsGeneratingPolynomial σ Ψ g ↔
      g ∈ ANTLocal.Ch18.vectorAnnihilator σ Ψ := Iff.rfl

theorem isGeneratingPolynomial_iff_aeval_smul_eq_zero
    (σ : Module.End F (ℕ → V)) (Ψ : ℕ → V) (g : F[X]) :
    IsGeneratingPolynomial σ Ψ g ↔ (aeval σ g) • Ψ = 0 := Iff.rfl

theorem isGeneratingPolynomial_iff (σ : Module.End F (ℕ → V)) (Ψ : ℕ → V) (g : F[X]) :
    IsGeneratingPolynomial σ Ψ g ↔
      ∀ i : ℕ, (aeval σ ((X : F[X]) ^ i * g)) • Ψ = 0 := by sorry

theorem zero_isGeneratingPolynomial (σ : Module.End F (ℕ → V)) (Ψ : ℕ → V) :
    IsGeneratingPolynomial σ Ψ (0 : F[X]) := by sorry

/-- Specializing to the actual shift gives the source's shifted pairing condition (18.1). -/
theorem isGeneratingPolynomial_shift_iff (Ψ : ℕ → V) (g : F[X]) :
    IsGeneratingPolynomial (ANTLocal.Ch18.shift (F := F)) Ψ g ↔
      ANTLocal.Ch18.generates g Ψ := by sorry
end GeneratingPolynomial
