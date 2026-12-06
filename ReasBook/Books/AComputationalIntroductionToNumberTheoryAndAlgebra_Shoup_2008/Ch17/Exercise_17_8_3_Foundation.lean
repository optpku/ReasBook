/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Notation_16_15_1

@[expose] public section

namespace ReversedLaurent

open ANTLocal.Ch16.Reversed

def UltimatelyPeriodic {F : Type*} (c : ℕ → F) : Prop :=
  ∃ pre period : ℕ, 0 < period ∧ ∀ i : ℕ, pre ≤ i → c (i+period)=c i

theorem ultimatelyPeriodic_iff {F : Type*} (c : ℕ → F) :
    UltimatelyPeriodic c ↔ ∃ pre period : ℕ, 0 < period ∧
      ∀ i : ℕ, pre ≤ i → c (i+period)=c i := Iff.rfl

def tailCoeff {F : Type*} (c : ℕ → F) (k i : ℕ) : F := c (k+i)

theorem tailCoeff_apply {F : Type*} (c : ℕ → F) (k i : ℕ) :
    tailCoeff c k i=c (k+i) := rfl

theorem tailCoeff_periodic {F : Type*} (c : ℕ → F) (k ℓ : ℕ)
    (hℓ : 0 < ℓ) (h : ∀ i : ℕ, k ≤ i → c (i+ℓ)=c i) :
    Function.Periodic (tailCoeff c k) ℓ := by sorry

theorem periodic_of_ultimatelyPeriodic {F : Type*} (c : ℕ → F)
    (hp : UltimatelyPeriodic c) :
    ∃ k ℓ : ℕ, 0 < ℓ ∧ Function.Periodic (tailCoeff c k) ℓ := by sorry

theorem coeff_mul_inv_one_sub_pow {F : Type*} [Field F]
    (x : Series F) (ℓ : ℕ) (hℓ : 0 < ℓ) (n : ℤ) :
    coeff (x*(1-(invX F)^ℓ)) n = coeff x n - coeff x (n+(ℓ:ℤ)) := by sorry

theorem ratFunc_mul_inv_one_sub_pow {F : Type*} [Field F] (ℓ : ℕ) :
    (X F)^ℓ*(1-(invX F)^ℓ) = (X F)^ℓ-1 := by sorry

end ReversedLaurent
