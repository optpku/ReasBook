/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.DirichletCharacter.Basic

@[expose] public noncomputable section
namespace NFQuarter
open DirichletCharacter
variable {a N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

lemma half_mul (hn : N = 4 * a) :
    ((2*a : ℕ) : ZMod N) * 2 = 0 := by
  conv_lhs => rhs; rw [← Nat.cast_ofNat (n:=2)]
  rw [← Nat.cast_mul,show 2*a*2 = N by omega,ZMod.natCast_self]

set_option maxHeartbeats 1100000 in
lemma half_char (hn : N = 4 * a) (hp : χ.IsPrimitive) :
    χ (1 + ((2*a : ℕ):ZMod N)) = -1 := by
  have ha : 0 < a := by have := NeZero.pos N; omega
  have ht : ((1 : ZMod N) + ((2*a : ℕ):ZMod N)) ^ 2 = 1 := by
    have h := half_mul hn
    have e : ((2*a : ℕ):ZMod N)^2 = 0 := by
      rw [pow_two]
      conv_lhs => rhs; rw [Nat.cast_mul,Nat.cast_ofNat]
      rw [← mul_assoc,h,zero_mul]
    rw [add_sq,one_pow,mul_one,mul_comm, h,e,add_zero,add_zero]
  apply (sq_eq_one_iff.mp (show χ (1+((2*a:ℕ):ZMod N)) ^ 2 = 1 by
    rw [← map_pow,ht,map_one])).resolve_left
  intro he
  have hd : 2*a ∣ N := ⟨2,by omega⟩
  have hf : χ.FactorsThrough (2*a) := by
    apply (factorsThrough_iff_ker_unitsMap hd).mpr
    intro x hx
    rw [MonoidHom.mem_ker,Units.ext_iff,MulChar.coe_toUnitHom,Units.val_one]
    rw [MonoidHom.mem_ker,Units.ext_iff,ZMod.unitsMap_val,ZMod.cast_eq_val,Units.val_one] at hx
    letI : NeZero (2*a) := ⟨by omega⟩
    have hr := congrArg ZMod.val hx
    rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (show 1 < 2*a by omega)] at hr
    have hlt := x.val.val_lt
    have hu : x.val.val / (2*a) < 2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*a)).mpr (by omega)
    have ht := Nat.mod_add_div x.val.val (2*a)
    have hval : x.val.val = 1 ∨ x.val.val = 1 + 2*a := by
      rcases (show ∀ s : ℕ, s < 2 → s = 0 ∨ s = 1 by omega) _ hu with h|h <;>
        rw [h] at ht <;> simp at ht <;> omega
    rw [← ZMod.natCast_zmod_val x.val]
    rcases hval with h|h
    · rw [h,Nat.cast_one,map_one]
    · rw [h,Nat.cast_add,Nat.cast_one,he]
  have hf' := (χ.mem_conductorSet_iff_conductor_dvd hd).mp hf
  rw [(isPrimitive_def χ).mp hp] at hf'
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hf'

set_option maxHeartbeats 1100000 in
lemma even_zero (hn : N = 4 * a) (k : ℕ) :
    χ ((2*k:ℕ):ZMod N) = 0 := by
  apply MulChar.map_nonunit
  rw [ZMod.isUnit_iff_coprime,hn]
  intro h
  have : Nat.Coprime 2 2 := (h.of_dvd_left (dvd_mul_right 2 k)).of_dvd_right
    (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) a)
  exact (by decide : ¬ Nat.Coprime 2 2) this

set_option maxHeartbeats 1100000 in
lemma half_shift (hn : N = 4 * a) (hp : χ.IsPrimitive) (n : ℕ) :
    χ (↑n + ((2*a:ℕ):ZMod N)) = -χ n := by
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk,← two_mul,← Nat.cast_add,← mul_add,even_zero χ hn,even_zero χ hn,neg_zero]
  · have e : (1 + ((2*a:ℕ):ZMod N)) * n = (n:ZMod N) + ((2*a:ℕ):ZMod N) := by
      rw [add_mul,one_mul]
      congr 1
      rw [hk,Nat.cast_add,Nat.cast_mul 2 k,Nat.cast_ofNat,Nat.cast_one,mul_add,← mul_assoc,
        half_mul hn,zero_mul,zero_add,mul_one]
    rw [← e,map_mul,half_char χ hn hp,neg_one_mul]
end NFQuarter
