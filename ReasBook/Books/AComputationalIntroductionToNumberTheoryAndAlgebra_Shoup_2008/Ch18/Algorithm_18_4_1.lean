/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Algorithm_18_4_2
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section

open Polynomial ANTLocal.Ch18
namespace AnnihilatingPolynomial
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- The constant coefficient of the minimal orbit polynomial is nonzero in the bijective case. -/
theorem vectorMinpoly_coeff_zero_ne_zero_of_bijective (τ : Module.End F V)
    (δ : V) (hbij : Function.Bijective τ) : (vectorMinpoly τ δ).coeff 0 ≠ 0 := by sorry

/-- Shoup §18.4 solves τ(γ)=δ by shifting the full minimal-polynomial coefficient sum. -/
theorem minimalPolyUnder_coeff_zero_smul_inv_eq_of_bijective (τ : Module.End F V)
    (δ γ : V) (hδ : δ ≠ 0) (hbij : Function.Bijective τ) (hγ : τ γ = δ) :
    let φ := vectorMinpoly τ δ
    γ = -(φ.coeff 0)⁻¹ •
      (∑ j ∈ Finset.range φ.natDegree, φ.coeff (j + 1) • (τ ^ j) δ) := by sorry

theorem bijective_orbit_solver (τ : Module.End F V) (δ : V) (hbij : Function.Bijective τ) :
    let φ := vectorMinpoly τ δ
    let γ := -(φ.coeff 0)⁻¹ •
      (∑ j ∈ Finset.range φ.natDegree, φ.coeff (j + 1) • (τ ^ j) δ)
    τ γ = δ ∧ ∀ v, τ v = δ → v = γ := by sorry
end AnnihilatingPolynomial
