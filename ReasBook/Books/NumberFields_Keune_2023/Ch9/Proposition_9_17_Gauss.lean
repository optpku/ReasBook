/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace NFQuad
open NumberField IsCyclotomicExtension
set_option backward.isDefEq.respectTransparency false

abbrev starP (p : ℕ) : ℤ := if p%4 = 1 then p else -(p:ℤ)
lemma get_root (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] (p : ℕ) (hp : 0 < p) (hd : p ∣ n) :
    ∃ z : L, IsPrimitiveRoot z p := by
  obtain ⟨k,hk⟩ := hd
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ NeZero.pos n : 0 < p*k)
  have h := (zeta_spec n ℚ L).pow_of_dvd hk0.ne' (hk ▸ dvd_mul_left k p : k ∣ n)
  rw [show n/k = p by rw [hk,Nat.mul_div_cancel _ hk0]] at h
  exact ⟨_,h⟩

set_option maxHeartbeats 1500000 in
lemma star_square (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] (p : ℕ) [Fact p.Prime] (ho : Odd p) (hd : p ∣ n) :
    ∃ x : L, x^2 = (starP p : L) := by
  obtain ⟨z,hz⟩ := get_root n L p (Fact.out : p.Prime).pos hd
  have hψ := AddChar.zmodChar_primitive_of_primitive_root p hz
  have hc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    obtain ⟨k,hk⟩ := ho; omega
  let f := Int.castRingHom L
  have hne := (MulChar.ringHomComp_ne_one_iff (show Function.Injective f from Int.cast_injective)).mpr (quadraticChar_ne_one hc)
  have he := gaussSum_sq hne ((quadraticChar_isQuadratic (ZMod p)).comp f) hψ
  refine ⟨_,he.trans ?_⟩
  rw [MulChar.ringHomComp_apply, quadraticChar_neg_one hc,ZMod.card,ZMod.χ₄_nat_eq_if_mod_four]
  have h2 : p%2 ≠ 0 := by obtain ⟨k,hk⟩ := ho;omega
  simp [f,starP,h2]

end NFQuad
