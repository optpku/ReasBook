/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_108_CM
public import NumberFields_Keune_2023.Ch5.Definition_5_34_CyclotomicClassNumber
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.ClassGroup.Basic

/-! # Proposition 15.66 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField

noncomputable section

universe u

namespace NumberField

theorem exists_surjective_classGroup_cyclotomic_maximalRealSubfield (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) :
    ∃ φ : ClassGroup (𝓞 (CyclotomicField p ℚ)) →*
        ClassGroup (𝓞 (maximalRealSubfield (CyclotomicField p ℚ))), Function.Surjective φ := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have h₂ := hp.two_le
  have hp₂ : 2 < p := by
    obtain ⟨k,hk⟩ := hodd
    omega
  letI : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  letI : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := CyclotomicField.isCyclotomicExtension _ _
  letI : IsCMField (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.Rat.isCMField _ (S := {p}) ⟨p,rfl,hp₂⟩
  exact NFCMClass.cm

theorem cyclotomicRealClassNumber_dvd_of_oddPrime (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    cyclotomicRealClassNumber p ∣ cyclotomicClassNumber p := by
  obtain ⟨φ,hφ⟩ := exists_surjective_classGroup_cyclotomic_maximalRealSubfield p hp hodd
  simpa only [cyclotomicRealClassNumber,cyclotomicClassNumber,classNumber,Nat.card_eq_fintype_card]
    using Subgroup.card_dvd_of_surjective φ hφ

end NumberField

end
