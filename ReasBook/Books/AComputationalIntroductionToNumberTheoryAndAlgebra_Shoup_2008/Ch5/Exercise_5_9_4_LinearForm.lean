/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_9_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_2_PrimeCount
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient

@[expose] public section

open Filter Asymptotics

namespace Nat

/-- The single form d m + a for a positive representative a of the residue class. -/
def dicksonAPFormCoeff (d : ℕ) : Fin 1 → ℕ := fun _ ↦ d

def dicksonAPFormShift (a : ℕ) : Fin 1 → ℤ := fun _ ↦ (a : ℤ)

theorem dicksonOmega_apForm_eq_one {d a p : ℕ} (hp : p.Prime) (hdvd : ¬ p ∣ d) :
    dicksonOmega (dicksonAPFormCoeff d) (dicksonAPFormShift a) p = 1 := by
  sorry

theorem dicksonOmega_apForm_eq_zero {d a p : ℕ} (ha : a.Coprime d)
    (hp : p.Prime) (hdvd : p ∣ d) :
    dicksonOmega (dicksonAPFormCoeff d) (dicksonAPFormShift a) p = 0 := by
  sorry

theorem dicksonSingularSeries_apForm {d a : ℕ} (hd : 0 < d) (ha : a.Coprime d) :
    dicksonSingularSeries (dicksonAPFormCoeff d) (dicksonAPFormShift a) =
      ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / p)⁻¹ := by
  sorry

theorem primeFactors_inv_one_sub (d : ℕ) (hd : 0 < d) :
    (∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / p)⁻¹) * (d.totient : ℝ) = (d : ℝ) := by
  sorry

/-- Since the form uses m ≥ 1, the initial term a is omitted from the progression count. -/
theorem dicksonCounting_apForm_eq_card {d a : ℕ} (hd : 0 < d) (ha : a ≤ d) (x : ℝ)
    (hx : 0 ≤ x) :
    dicksonCounting (dicksonAPFormCoeff d) (dicksonAPFormShift a) x +
      (if a.Prime then 1 else 0) =
      primesInAP (a + (d : ℝ) * ⌊x⌋₊) d a := by
  sorry

end Nat
