/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Fields

@[expose] public noncomputable section
open IsLocalRing Polynomial Module
namespace NFLift
set_option backward.isDefEq.respectTransparency false

lemma reduce_gen (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] {x : B} (h : Algebra.adjoin A {x} = ⊤) :
    Algebra.adjoin (ResidueField A) {residue B x} = ⊤ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top] at h ⊢
  intro y
  obtain ⟨z,rfl⟩ := residue_surjective (R := B) y
  obtain ⟨f,rfl⟩ := h z
  exact ⟨f.map (residue A),(map_aeval_eq_aeval_map (φ := residue A) (ψ := residue B)
    rfl f x).symm⟩

set_option maxHeartbeats 1050000 in
lemma reduce_root {B : Type*} [CommRing B] [IsLocalRing B] {x : B} {m : ℕ}
    [NeZero m] (hm : IsUnit (m : B)) (hx : IsPrimitiveRoot x m) :
    IsPrimitiveRoot (residue B x) m := by
  refine ⟨by rw [← map_pow,hx.pow_eq_one,map_one],fun d hd => hx.dvd_of_pow_eq_one d ?_⟩
  let f : B[X] := X^m - C 1
  have h1 : f.eval 1 = 0 := by simp [f]
  have h2 : f.eval (x^d) = 0 := by
    simp only [f,eval_sub,eval_pow,eval_X,eval_C]
    rw [← pow_mul,mul_comm d m,pow_mul,hx.pow_eq_one,one_pow,sub_self]
  have hu : IsUnit (f.derivative.eval 1) := by simpa [f,derivative_X_pow] using hm
  refine (eq_of_eval_eq_zero_of_not_isUnit_sub h1 h2 ?_ hu).symm
  rw [← residue_ne_zero_iff_isUnit]
  simp [hd]

set_option maxHeartbeats 1050000 in
lemma residue_degree (k l : Type*) [Field k] [Field l] [Algebra k l] [Finite k] [Finite l]
    (n : ℕ) (hn : 0 < n) (x : l) (hx : IsPrimitiveRoot x (Nat.card k ^ n - 1))
    (hg : Algebra.adjoin k {x} = ⊤) : finrank k l = n := by
  letI := Fintype.ofFinite k
  have hk : 1 < Nat.card k := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hq : 1 < Nat.card k ^ n := one_lt_pow₀ hk hn.ne'
  haveI : NeZero (Nat.card k ^ n - 1) := ⟨Nat.sub_ne_zero_of_lt hq⟩
  have hd : Nat.card k ^ n - 1 ≤ Nat.card l - 1 := Nat.le_of_dvd
    (Nat.sub_pos_of_lt (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)) (primitive_dvd hx)
  have hpow : (FiniteField.frobeniusAlgHom k l)^n = 1 := by
    apply AlgHom.ext_of_adjoin_eq_top hg
    intro y hy
    have ey : y = x := Set.mem_singleton_iff.mp hy
    subst y
    rw [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,AlgHom.one_apply,
      ← Nat.card_eq_fintype_card]
    change x ^ (Nat.card k ^ n) = x
    conv_lhs => rw [← Nat.sub_add_cancel hq.le,pow_succ,hx.pow_eq_one,one_mul]
  have hle := orderOf_dvd_of_pow_eq_one hpow
  rw [FiniteField.orderOf_frobeniusAlgHom] at hle
  apply Nat.le_antisymm (Nat.le_of_dvd hn hle)
  by_contra! hlt
  have hlt' := Nat.pow_lt_pow_right hk hlt
  rw [← card_pow k l] at hlt'
  omega
end NFLift
