/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_9_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_9_4_LinearForm

@[expose] public section

open Filter Asymptotics

namespace Nat

/-- Exercise 5.27. Apply the conjecture with one form d m + a and rescale the counting bound. -/
theorem primesInAP_isEquivalent_of_dicksonConjecture (hDickson : dicksonConjecture)
    {d a : ℕ} (hd : 0 < d) (hlt : a < d) (ha : a.Coprime d) :
    (fun x : ℝ ↦ (primesInAP x d a : ℝ)) ~[atTop]
      (fun x : ℝ ↦ x / ((d.totient : ℝ) * Real.log x)) := by
  sorry

theorem primesInAP_isEquivalent_of_int_coprime (hDickson : dicksonConjecture)
    {d a : ℤ} (hd : 1 < d) (ha : a.gcd d = 1) :
    (fun x : ℝ ↦ (primesInAP x d.toNat (a % d).toNat : ℝ)) ~[atTop]
      (fun x : ℝ ↦ x / ((d.toNat.totient : ℝ) * Real.log x)) := by
  sorry

end Nat
