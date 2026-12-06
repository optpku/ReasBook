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

/-- Equation (18.7) for the vector's minimal orbit polynomial. -/
theorem Algorithm_18_4_4 (τ : Module.End F V) (β : V) (hβ : β ≠ 0) :
    let φ := vectorMinpoly τ β
    ∑ j ∈ Finset.range (φ.natDegree + 1), φ.coeff j • (τ ^ j) β = 0 := by sorry

theorem minimalPolyUnder_natDegree_pos (τ : Module.End F V) (β : V) (hβ : β ≠ 0) :
    0 < (vectorMinpoly τ β).natDegree := by sorry

theorem minimalPolyUnder_coeff_natDegree (τ : Module.End F V) (β : V)
    (hex : ∃ g : F[X], g ≠ 0 ∧ (aeval τ g) β = 0) :
    (vectorMinpoly τ β).coeff (vectorMinpoly τ β).natDegree = 1 := by sorry

/-- The nonzero tail gives a kernel vector when the constant coefficient vanishes. -/
theorem nonbijective_orbit_tail (τ : Module.End F V) (β : V)
    (hτ : ¬ Function.Bijective τ) (hβ : β ≠ 0) :
    let φ := vectorMinpoly τ β
    let γ := ∑ j ∈ Finset.range φ.natDegree, φ.coeff (j + 1) • (τ ^ j) β
    γ ≠ 0 ∧ τ γ + φ.coeff 0 • β = 0 ∧
      (φ.coeff 0 = 0 → τ γ = 0) ∧
      (φ.coeff 0 ≠ 0 → β ∈ LinearMap.range τ) := by sorry
end AnnihilatingPolynomial
