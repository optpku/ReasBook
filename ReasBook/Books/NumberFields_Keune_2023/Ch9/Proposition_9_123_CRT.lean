/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public noncomputable section
namespace NFCRT
variable {a b : ℕ} [NeZero a] [NeZero b] [NeZero (Nat.lcm a b)]

set_option maxHeartbeats 900000 in
lemma prod_eval (u : DirichletCharacter ℂ a) (v : DirichletCharacter ℂ b)
    (h : a.Coprime b) (k : ℕ) :
    u.mul v k = u k * v k := by
  by_cases hc : k.Coprime (Nat.lcm a b)
  · rw [DirichletCharacter.mul, MulChar.mul_apply]
    have e (d : ℕ) (w : DirichletCharacter ℂ d) (hd : d ∣ Nat.lcm a b) :
        w.changeLevel hd k = w k := by
      have ht := w.changeLevel_eq_cast_of_dvd hd (ZMod.unitOfCoprime k hc)
      rwa [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd] at ht
    rw [e a u, e b v]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    rw [h.lcm_eq_mul,Nat.coprime_mul_iff_right] at hc
    by_cases ha : k.Coprime a
    · rw [MulChar.map_nonunit v (by rw [ZMod.isUnit_iff_coprime];exact fun hb => hc ⟨ha,hb⟩),mul_zero]
    · rw [MulChar.map_nonunit u (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]

set_option maxHeartbeats 900000 in
lemma bij (h : a.Coprime b) :
    Function.Bijective (fun z : ZMod a × ZMod b =>
      ((b*z.1.val+a*z.2.val : ℕ) : ZMod (Nat.lcm a b))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, h.lcm_eq_mul]⟩
  rintro ⟨x,y⟩ ⟨w,z⟩ he
  have l := congrArg (fun t : ZMod (Nat.lcm a b) => (ZMod.cast t : ZMod a)) he
  have r := congrArg (fun t : ZMod (Nat.lcm a b) => (ZMod.cast t : ZMod b)) he
  simp only [ZMod.cast_natCast (Nat.dvd_lcm_left a b)] at l
  simp only [Nat.cast_add,Nat.cast_mul,
    ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val] at l
  simp only [ZMod.cast_natCast (Nat.dvd_lcm_right a b)] at r
  simp only [Nat.cast_add,Nat.cast_mul,
    ZMod.natCast_self,zero_mul,zero_add,ZMod.natCast_zmod_val] at r
  exact Prod.ext ((ZMod.isUnit_iff_coprime b a |>.mpr h.symm).mul_left_cancel l)
    ((ZMod.isUnit_iff_coprime a b |>.mpr h).mul_left_cancel r)

lemma std_nat {n : ℕ} [NeZero n] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod n) = Complex.exp (2 * Real.pi * Complex.I * k / n) := by
  simpa using (ZMod.stdAddChar_coe (N := n) (k : ℤ))

set_option maxHeartbeats 900000 in
lemma additive (h : a.Coprime b) (x : ZMod a) (y : ZMod b) :
    ZMod.stdAddChar ((b*x.val+a*y.val : ℕ) : ZMod (Nat.lcm a b)) =
    ZMod.stdAddChar x * ZMod.stdAddChar y := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne a
  have hb : (b : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne b
  rw [std_nat]
  have ex := std_nat (n := a) x.val
  have ey := std_nat (n := b) y.val
  rw [ZMod.natCast_zmod_val] at ex ey
  rw [ex,ey,← Complex.exp_add,h.lcm_eq_mul]
  congr 1
  push_cast
  field_simp

set_option maxHeartbeats 900000 in
lemma gaussian (u : DirichletCharacter ℂ a) (v : DirichletCharacter ℂ b) (h : a.Coprime b) :
    gaussSum (u.mul v) ZMod.stdAddChar =
    (u b * v a) * (gaussSum u ZMod.stdAddChar * gaussSum v ZMod.stdAddChar) := by
  let e := Equiv.ofBijective _ (bij h)
  unfold gaussSum
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change u.mul v ((b*x.val+a*y.val : ℕ) : ZMod (Nat.lcm a b)) *
    ZMod.stdAddChar ((b*x.val+a*y.val : ℕ) : ZMod (Nat.lcm a b)) = _
  rw [prod_eval u v h, additive h]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,zero_add,
    ZMod.natCast_zmod_val,map_mul]
  ring
end NFCRT
