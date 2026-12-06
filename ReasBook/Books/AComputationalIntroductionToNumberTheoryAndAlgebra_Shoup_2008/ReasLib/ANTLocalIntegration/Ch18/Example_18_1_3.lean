/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_7
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section

open Polynomial ANTLocal.Ch18
namespace AnnihilatingPolynomial
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The polynomial pairing with the orbit i ↦ τⁱβ is polynomial evaluation at τ on β. -/
theorem star_eq_sum (τ : Module.End F V) (β : V) (g : F[X]) :
    (aeval τ g) β = ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j • (τ ^ j) β := by sorry

theorem star_shift_eq (τ : Module.End F V) (β : V) (g : F[X]) (i : ℕ) :
    (aeval τ ((X : F[X]) ^ i * g)) β = (τ ^ i) ((aeval τ g) β) := by sorry

theorem isGeneratingPolynomialOfSequence_iff_aeval_smul_eq_zero
    (τ : Module.End F V) (β : V) (g : F[X]) :
    generates g (fun i => (τ ^ i) β) ↔ (aeval τ g) β = 0 := by sorry

theorem isGeneratingPolynomialOfSequence_iff_star_eq_zero
    (τ : Module.End F V) (β : V) (g : F[X]) :
    generates g (fun i => (τ ^ i) β) ↔
      ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j • (τ ^ j) β = 0 := by sorry

theorem isGeneratingPolynomialOfSequence_iff_shifted_star_eq_zero
    (τ : Module.End F V) (β : V) (g : F[X]) :
    generates g (fun i => (τ ^ i) β) ↔
      ∀ i : ℕ, (aeval τ ((X : F[X]) ^ i * g)) β = 0 := by sorry

theorem orbit_minpoly_eq (τ : Module.End F V) (β : V) :
    sequenceMinpoly (F := F) (fun i => (τ ^ i) β) = vectorMinpoly τ β := by sorry

theorem minimalPolyEnd_ne_zero [FiniteDimensional F V] (τ : Module.End F V) (β : V) :
    vectorMinpoly τ β ≠ 0 := by sorry

theorem natDegree_minimalPolyEnd_eq_isLeast_linearDependent [FiniteDimensional F V]
    (τ : Module.End F V) (β : V) :
    IsLeast {n : ℕ | ¬ LinearIndependent F (fun j : Fin (n + 1) => (τ ^ j.val) β)}
      (vectorMinpoly τ β).natDegree := by sorry

theorem natDegree_minimalPolyEnd_le [FiniteDimensional F V]
    (τ : Module.End F V) (β : V) {ell : ℕ}
    (hℓ : 0 < ell) (hℓdim : Module.finrank F V = ell) :
    (vectorMinpoly τ β).natDegree ≤ ell := by sorry
end AnnihilatingPolynomial
