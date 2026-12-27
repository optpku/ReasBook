/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_141_Small

@[expose] public noncomputable section
namespace NFSign
open DirichletCharacter Complex

set_option maxHeartbeats 900000 in
lemma good_one (χ : DirichletCharacter ℂ 1) : Good χ := by
  have h (x : ZMod 1) : χ x = 1 := by rw [Subsingleton.elim x 1,map_one]
  constructor
  · refine ⟨1,one_pos,?_⟩
    have hu : (Finset.univ : Finset (ZMod 1)) = {0} := by decide
    simp only [gaussSum,hu,Finset.sum_singleton,h,AddChar.map_zero_eq_one,one_mul,if_true,ofReal_one]
  · intro n _
    simp [h]

set_option maxHeartbeats 900000 in
lemma good_four : Good chiNegOne := by
  have he : chiNegOne (-1) = -1 := by
    change (ZMod.χ₄ (-1) : ℂ) = -1
    rw [show ZMod.χ₄ (-1) = (-1:ℤ) by decide]; norm_num
  constructor
  · refine ⟨Real.sqrt 4,by positivity,?_⟩
    rw [gaussSum_chiNegOne_eq_sqrt_neg_four,he]
    norm_num [Complex.sqrt_eq_real_add_ite]
  · intro n hn
    rw [he,Nat.cast_ofNat,jacobiSym.at_four hn]
    change (ZMod.χ₄ n : ℂ) = _
    split
    · rename_i h
      rw [ZMod.χ₄_nat_one_mod_four h]; norm_num
    · rw [Nat.odd_iff] at hn
      rw [ZMod.χ₄_nat_three_mod_four (show n%4 = 3 by omega)]; norm_num

set_option maxHeartbeats 900000 in
lemma eight_val (n : ℕ) (hn : Odd n) : jacobiSym 8 n = ZMod.χ₈ n := by
  rw [show (8:ℤ)=2*4 by norm_num,jacobiSym.mul_left,jacobiSym.at_two hn,
    jacobiSym.at_four hn,mul_one]

set_option maxHeartbeats 900000 in
lemma good_eight : Good chiTwo ∧ Good chiNegTwo := by
  have he : chiTwo (-1) = 1 := by
    change (ZMod.χ₈ (-1) : ℂ) = 1
    rw [show ZMod.χ₈ (-1) = (1:ℤ) by decide]; norm_num
  have he' : chiNegTwo (-1) = -1 := by
    change (ZMod.χ₈' (-1) : ℂ) = -1
    rw [show ZMod.χ₈' (-1) = (-1:ℤ) by decide]; norm_num
  refine ⟨⟨⟨Real.sqrt 8,by positivity,?_⟩,?_⟩,⟨⟨Real.sqrt 8,by positivity,?_⟩,?_⟩⟩
  · rw [gaussSum_chiTwo_eq_sqrt_eight,he]
    norm_num [Complex.sqrt_eq_real_add_ite]
  · intro n hn
    rw [he,Nat.cast_ofNat,eight_val n hn]
    simp only [ite_self,mul_one];rfl
  · rw [gaussSum_chiNegTwo_eq_sqrt_neg_eight,he']
    norm_num [Complex.sqrt_eq_real_add_ite]
  · intro n hn
    rw [he',Nat.cast_ofNat,eight_val n hn]
    change (ZMod.χ₈' n : ℂ) = _
    rw [← jacobiSym.at_neg_two hn,jacobiSym.neg _ hn,jacobiSym.at_two hn]
    split
    · rename_i h
      rw [ZMod.χ₄_nat_one_mod_four h]; norm_num
    · rw [Nat.odd_iff] at hn
      rw [ZMod.χ₄_nat_three_mod_four (show n%4 = 3 by omega)]; norm_num
end NFSign
