/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Proposition_4_39_Moebius
public import Mathlib.GroupTheory.GroupAction.Basic

/-! # Proposition 4.20 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace Complex

instance instMulActionMoebius :
    MulAction (GL (Fin 2) ℤ) {z : ℂ // z ∉ Set.range (fun q : ℚ ↦ (q : ℂ))} where
  smul A z := ⟨moebius A z.1, moebius_notMem_range A z.2⟩
  one_smul z := by
    apply Subtype.ext
    change moebius 1 z = z
    simp [moebius]
  mul_smul A B z := by
    apply Subtype.ext
    change moebius (A * B) z = moebius A (moebius B z)
    apply (div_eq_div_iff (denom_moebius_ne_zero (A * B) z.2)
      (denom_moebius_ne_zero A (moebius_notMem_range B z.2))).mpr
    have hB := denom_moebius_ne_zero B z.2
    simp only [moebius, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Int.cast_add, Int.cast_mul]
    field_simp [hB]
    ring

theorem coe_moebius_smul (A : GL (Fin 2) ℤ) (z : {z : ℂ // z ∉ Set.range (fun q : ℚ ↦ (q : ℂ))}) :
    ((A • z : {z : ℂ // z ∉ Set.range (fun q : ℚ ↦ (q : ℂ))}) : ℂ) = moebius A (z : ℂ) := rfl

end Complex
