/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_141_Prime
public import NumberFields_Keune_2023.Ch9.Proposition_9_124

@[expose] public noncomputable section
namespace NFSign
open DirichletCharacter Complex

set_option maxHeartbeats 1200000 in
lemma classify4 (χ : DirichletCharacter ℂ 4) (hp : χ.IsPrimitive) : χ = chiNegOne := by
  have h : χ (-1) = -1 := by
    rcases χ.even_or_odd with e|e
    · have he : χ = 1 := by
        apply MulChar.ext
        intro x
        rw [MulChar.one_apply_coe]
        rcases (show ∀ a : (ZMod 4)ˣ, a.val = 1 ∨ a.val = -1 by decide) x with h|h
        · rw [h,map_one]
        · rw [h]; exact e
      rw [isPrimitive_def,he,conductor_one] at hp
      contradiction
    · exact e
  apply MulChar.ext
  intro x
  rcases (show ∀ a : (ZMod 4)ˣ, a.val = 1 ∨ a.val = -1 by decide) x with hx|hx
  · rw [hx,map_one,map_one]
  · rw [hx,h]
    change -1 = ((ZMod.χ₄ (-1) : ℤ) : ℂ)
    rw [show ZMod.χ₄ (-1) = (-1:ℤ) by decide]
    norm_num

set_option maxHeartbeats 1200000 in
lemma five_value (χ : DirichletCharacter ℂ 8) (hp : χ.IsPrimitive) :
    χ 5 = -1 := by
  have hh : (5 : ZMod 8)^2 = 1 := by decide
  apply (sq_eq_one_iff.mp (show χ 5 ^ 2 = 1 by rw [← map_pow,hh,map_one])).resolve_left
  intro e
  have h : χ.FactorsThrough 4 := by
    apply (factorsThrough_iff_ker_unitsMap (by decide : 4 ∣ 8)).mpr
    intro x hx
    rw [MonoidHom.mem_ker,Units.ext_iff,MulChar.coe_toUnitHom,Units.val_one]
    rw [MonoidHom.mem_ker,Units.ext_iff,ZMod.unitsMap_val,Units.val_one] at hx
    rcases (show ∀ a : (ZMod 8)ˣ, (ZMod.cast a.val : ZMod 4) = 1 →
        a.val = 1 ∨ a.val = 5 by decide) x hx with he|he
    · rw [he,map_one]
    · rw [he,e]
  have hd := (χ.mem_conductorSet_iff_conductor_dvd (by decide : 4 ∣ 8)).mp h
  rw [(isPrimitive_def χ).mp hp] at hd
  exact (by decide : ¬8 ∣ 4) hd

set_option maxHeartbeats 1200000 in
lemma classify8 (χ : DirichletCharacter ℂ 8) (hp : χ.IsPrimitive) :
    χ = chiTwo ∨ χ = chiNegTwo := by
  have h5 := five_value χ hp
  have he (u : DirichletCharacter ℂ 8) (h : χ (-1) = u (-1)) (hv : u 5 = -1) : χ = u := by
    apply MulChar.ext
    intro x
    rcases (show ∀ a : (ZMod 8)ˣ, a.val = 1 ∨ a.val = -1 ∨ a.val = 5 ∨
        a.val = (-1)*5 by decide) x with hx|hx|hx|hx
    · rw [hx,map_one,map_one]
    · rw [hx,h]
    · rw [hx,h5,hv]
    · rw [hx,map_mul,map_mul,h,h5,hv]
  rcases χ.even_or_odd with e|e
  · left
    apply he
    · change χ (-1) = (ZMod.χ₈ (-1) : ℂ)
      rw [show ZMod.χ₈ (-1) = (1:ℤ) by decide,Int.cast_one]; exact e
    · change (ZMod.χ₈ 5 : ℂ) = -1
      rw [show ZMod.χ₈ 5 = (-1:ℤ) by decide]; norm_num
  · right
    apply he
    · change χ (-1) = (ZMod.χ₈' (-1) : ℂ)
      rw [show ZMod.χ₈' (-1) = (-1:ℤ) by decide,Int.cast_neg,Int.cast_one]; exact e
    · change (ZMod.χ₈' 5 : ℂ) = -1
      rw [show ZMod.χ₈' 5 = (-1:ℤ) by decide]; norm_num
end NFSign
