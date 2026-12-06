/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_4
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section

open Polynomial ANTLocal.Ch18
namespace GeneratingPolynomial

/-- Equation (18.6), with φ the minimal polynomial of the orbit of δ. -/
theorem sum_minimalPolynomial_smul_tau_pow {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (τ : Module.End F V) (δ : V) (φ : F[X])
    (hmin : φ = vectorMinpoly τ δ) (hbij : Function.Bijective τ) (hpos : 0 < φ.natDegree) :
    ∑ j ∈ Finset.range (φ.natDegree + 1), φ.coeff j • (τ ^ j) δ = 0 := by sorry
end GeneratingPolynomial
