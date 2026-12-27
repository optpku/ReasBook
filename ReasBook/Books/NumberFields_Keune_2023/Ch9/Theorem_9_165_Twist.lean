/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_159

@[expose] public noncomputable section
namespace NFTwist
open DirichletCharacter

lemma cond_mul {n : ℕ} [NeZero n] (u v : DirichletCharacter ℂ n)
    (hc : u.conductor.Coprime v.conductor) : u.conductor ∣ (u*v).conductor := by
  have h := conductor_mul_dvd_lcm_conductor (u*v) v⁻¹
  rw [mul_inv_cancel_right,conductor_inv] at h
  exact hc.dvd_of_dvd_mul_right (dvd_trans h (Nat.lcm_dvd_mul _ _))

set_option maxHeartbeats 1200000 in
lemma prim_mul {a b : ℕ} [NeZero a] [NeZero b] [NeZero (Nat.lcm a b)]
    (u : DirichletCharacter ℂ a) (v : DirichletCharacter ℂ b)
    (hu : u.IsPrimitive) (hv : v.IsPrimitive) (hc : a.Coprime b) :
    (u.mul v).IsPrimitive := by
  let x := u.changeLevel (Nat.dvd_lcm_left a b)
  let y := v.changeLevel (Nat.dvd_lcm_right a b)
  have hx : x.conductor = a := by unfold x;rw [conductor_changeLevel]; exact hu
  have hy : y.conductor = b := by unfold y; rw [conductor_changeLevel];exact hv
  have he : x.conductor.Coprime y.conductor := by rwa [hx,hy]
  rw [isPrimitive_def]
  refine Nat.dvd_antisymm (conductor_dvd_level _) (Nat.lcm_dvd ?_ ?_)
  · simpa only [hx] using! cond_mul x y he
  · simpa only [hy,mul_comm y x] using! cond_mul y x he.symm

set_option maxHeartbeats 1200000 in
lemma prim_four : chiNegOne.IsPrimitive := by
  let d := chiNegOne.conductor
  have hd : d ∣ 4 := conductor_dvd_level _
  have he : d = 1 ∨ d = 2 ∨ d = 4 := by
    have h : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
    have hl := Nat.le_of_dvd (by decide) hd
    have ht : d ≠ 3 := fun e => (by decide : ¬3 ∣ (4:ℕ)) (e ▸ hd)
    omega
  have hv := chiNegOne.primitiveCharacter_apply_of_isCoprime (a := (-1:ℤ)) ⟨-1,0,by simp⟩
  have hm : chiNegOne (-1) = -1 := by
    change ((ZMod.χ₄ (-1) : ℤ):ℂ) = -1
    rw [show ZMod.χ₄ (-1) = (-1:ℤ) by decide];norm_num
  rw [Int.cast_neg,Int.cast_one,Int.cast_neg,Int.cast_one,hm] at hv
  change d = 4
  by_contra hn
  have hd2 : d ∣ 2 := by rcases he with h|h|h <;> simp_all
  have h2 : (2 : ZMod chiNegOne.conductor) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd2
  have h1 : (-1:ZMod chiNegOne.conductor) = 1 := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [one_add_one_eq_two,h2]
  rw [h1,map_one] at hv
  norm_num at hv

lemma quad_mul {N : ℕ} (χ : DirichletCharacter ℂ N) (hq : χ.IsQuadratic) :
    (chiNegOne.mul χ).IsQuadratic := by
  rw [MulChar.isQuadratic_iff_sq_eq_one,DirichletCharacter.mul,mul_pow,← map_pow,← map_pow,
    hq.sq_eq_one,isQuadratic_chiNegOne.sq_eq_one,map_one,map_one,mul_one]
end NFTwist
