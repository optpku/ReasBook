/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import NumberFields_Keune_2023.Ch8.Theorem_8_65_PartialZeta
public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

namespace NumberField

theorem dedekindZeta_eq_LSeries_countOfNorm (K : Type u) [Field K] [NumberField K] (s : ℂ) :
    dedekindZeta K s = LSeries (fun n ↦ (NumberField.Ideal.countOfNorm K n : ℂ)) s := by
  unfold dedekindZeta
  apply LSeries_congr
  intro n hn
  let e :
      {I : (Ideal (𝓞 K))⁰ //
        _root_.Ideal.absNorm (I : Ideal (𝓞 K)) = n} ≃
      {I : Ideal (𝓞 K) // _root_.Ideal.absNorm I = n} :=
    { toFun := fun I => ⟨I.val.val, I.property⟩
      invFun := fun I =>
        ⟨⟨I.val, mem_nonZeroDivisors_of_ne_zero (by
          intro hI
          apply hn
          have hbot : I.val = ⊥ := hI
          exact I.property.symm.trans (by
            rw [hbot, _root_.Ideal.absNorm_bot]))⟩, I.property⟩
      left_inv := by
        intro I
        rfl
      right_inv := by
        intro I
        rfl }
  unfold NumberField.Ideal.countOfNorm
  exact congrArg (fun m : ℕ => (m : ℂ)) (Nat.card_congr e.symm)

end NumberField
