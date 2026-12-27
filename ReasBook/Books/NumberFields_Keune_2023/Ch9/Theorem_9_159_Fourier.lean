/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Log
public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Class

@[expose] public noncomputable section
namespace NFQuarter
open HurwitzZeta Complex ZMod Finset
open scoped Real
variable {N : ℕ} [NeZero N]

lemma char_point (j : ZMod N) (hj : j ≠ 0) :
    expZeta (toAddCircle j) 1 =
    -(Real.log (2 * Real.sin (π*(j.val/N))) : ℂ) - ((π:ℂ)*(j.val/N)-π/2)*I := by
  have ha := toAddCircle_eq_zero.not.mpr hj
  rw [toAddCircle_apply] at ha ⊢
  have h0 : 0 < (j.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ((val_eq_zero j).not.mpr hj)
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  simpa only [ofReal_div,ofReal_natCast] using exp_val _ ha (div_pos h0 hn) ((div_lt_one hn).mpr (by exact_mod_cast j.val_lt))

set_option maxHeartbeats 1300000 in
lemma diff_neg (j : ZMod N) (hj : j ≠ 0) :
    expZeta (toAddCircle (-j)) 1 - expZeta (toAddCircle j) 1 =
      (2*(π:ℂ)*(j.val/N)-π)*I := by
  letI : NeZero j := ⟨hj⟩
  rw [char_point (-j) (neg_ne_zero.mpr hj),char_point j hj,val_neg_of_ne_zero]
  rw [Nat.cast_sub j.val_lt.le,Nat.cast_sub j.val_lt.le]
  have hn0 : (N:ℝ) ≠ 0 := NeZero.ne _
  have h : π*(((N:ℝ)-j.val)/N) = π - π*(j.val/N) := by field_simp
  rw [h,Real.sin_pi_sub]
  have hn : (N:ℂ) ≠ 0 := NeZero.ne _
  field_simp
  ring

lemma sum_range_val (χ : DirichletCharacter ℂ N) :
    ∑ j : ZMod N, χ j * (j.val:ℂ) = ∑ k ∈ range N, χ k * (k:ℂ) := by
  refine sum_bij' (fun j _ => j.val) (fun k _ => (k:ZMod N)) (fun j _ => mem_range.mpr j.val_lt)
    (fun _ _ => mem_univ _) (fun j _ => natCast_zmod_val j) ?_ ?_
  · intro k hk
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hk)]
  · intro j _
    rw [natCast_zmod_val]

set_option maxHeartbeats 1300000 in
lemma fourier_value (χ : DirichletCharacter ℂ N) (ho : χ (-1) = -1)
    (h0 : χ 0 = 0) (hne : χ ≠ 1) :
    ∑ j : ZMod N, χ j * expZeta (toAddCircle (-j)) 1 =
    ((π:ℂ)*I/N) * ∑ k ∈ range N, χ k * (k:ℂ) := by
  have ep : ∑ j : ZMod N, χ j * expZeta (toAddCircle (-j)) 1 =
      ∑ j : ZMod N, -(χ j * expZeta (toAddCircle j) 1) := by
    refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
    intro j
    simp only [Equiv.neg_apply]
    have hj : χ (-j) = -χ j := by rw [← neg_one_mul j,map_mul,ho,neg_one_mul]
    rw [hj];ring
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [two_mul]
  conv_lhs => rhs; rw [ep]
  have hz : ∑ j : ZMod N, χ j = 0 := MulChar.sum_eq_zero_of_ne_one hne
  rw [← sum_add_distrib,← sum_range_val,← mul_assoc]
  conv_rhs => rw [← sub_zero (2 * _ * ∑ j : ZMod N, χ j * (j.val:ℂ)),← mul_zero ((π:ℂ)*I),← hz]
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · simp [hj,h0]
  rw [← sub_eq_add_neg,← mul_sub,diff_neg j hj]
  ring
end NFQuarter
