/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Tactic.Abel
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

@[expose] public noncomputable section
open scoped NumberField nonZeroDivisors Pointwise
namespace NumberField.Different
open Module
universe u v
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Ideal.Quotient.field
section
variable {B : Type u} [CommRing B] [IsDedekindDomain B]

set_option maxHeartbeats 850000 in
open scoped Classical in
lemma change_lift (Q : Ideal B) [Q.IsMaximal] (hQ : Q ≠ ⊥)
    {n : ℕ} (hn : (n : B) ∉ Q) (x : B) :
    ∃ z : B, Ideal.Quotient.mk Q z = 1 ∧ (x*z)^n - 1 ∉ Q^2 := by
  by_cases h : x^n - 1 ∈ Q^2
  · have hlt : Q^2 < Q := by simpa using Ideal.pow_succ_lt_pow hQ 1
    obtain ⟨t,ht,ht'⟩ := SetLike.exists_of_lt hlt
    have he : Ideal.Quotient.mk Q (1 + t) = 1 := by
      rw [map_add,map_one,Ideal.Quotient.eq_zero_iff_mem.mpr ht,add_zero]
    refine ⟨1+t,he,fun hbad => ?_⟩
    have hsum : (∑ i ∈ Finset.range n, (1+t)^i) ∉ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem] at hn ⊢
      simpa only [map_sum,map_pow,he,one_pow,Finset.sum_const,Finset.card_range,
        nsmul_eq_mul,mul_one,map_natCast] using hn
    have hpow : (1+t)^n - 1 ∈ Q^2 := by
      have := (Q^2).sub_mem hbad ((Q^2).mul_mem_right ((1+t)^n) h)
      rw [show (x * (1+t))^n - 1 - (x^n-1)*(1+t)^n = (1+t)^n-1 by rw [mul_pow];ring] at this
      exact this
    rw [← geom_sum_mul,add_sub_cancel_left] at hpow
    exact ht' ((Ideal.IsMaximal.mul_mem_pow Q hpow).resolve_left hsum)
  exact ⟨1,map_one _,by simpa using h⟩

set_option maxHeartbeats 850000 in
lemma select_factor (Q : Ideal B) [hQm : Q.IsMaximal] (hQ : Q ≠ ⊥) {a : B} (ha : a ≠ 0)
    (r : B ⧸ Q) : ∃ x : B, Ideal.Quotient.mk Q x = r ∧
      ∀ P : Ideal B, P.IsMaximal → a ∈ P → P ≠ Q → x ∈ P := by
  have h0 : Ideal.span {a} ≠ (0 : Ideal B) := mt Ideal.span_singleton_eq_bot.mp ha
  obtain ⟨I,hI,hn⟩ := (FiniteMultiplicity.of_prime_left
    (Ideal.prime_of_isPrime hQ inferInstance) h0).exists_eq_pow_mul_and_not_dvd
  rw [Ideal.dvd_iff_le] at hn
  obtain ⟨y,hy,hy'⟩ := SetLike.not_le_iff_exists.mp hn
  obtain ⟨v,u,hu,huv⟩ := hQm.exists_inv hy'
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨b*(v*y),?_,?_⟩
  · have he := congrArg (Ideal.Quotient.mk Q) huv
    rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hu,add_zero,map_one] at he
    rw [map_mul,he,mul_one,hb]
  intro P hP haP hne
  have hh : Ideal.span {a} ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haP)
  rw [hI,hP.isPrime.mul_le] at hh
  rcases hh with h | h
  · have hle : Q ≤ P := by
      intro t ht
      exact hP.isPrime.radical.le ⟨_,h (Ideal.pow_mem_pow ht _)⟩
    exact (hne (hQm.eq_of_le hP.ne_top hle).symm).elim
  · exact P.mul_mem_left _ (P.mul_mem_left _ (h hy))

variable [Module.Finite ℤ B]

set_option maxHeartbeats 850000 in
lemma descent_to_order (Q : Ideal B) [hQ : Q.IsMaximal] (C : Subalgebra ℤ B)
    (he : Ideal.map (algebraMap C B) (Ideal.comap (algebraMap C B) Q) = Q)
    (hs : ∀ y : B, ∃ x ∈ C, Ideal.Quotient.mk Q x = Ideal.Quotient.mk Q y) :
    ∃ c ∉ Q, ∀ y : B, c * y ∈ C := by
  let N := Submodule.span C ({1} : Set B)
  let J := Ideal.comap (algebraMap C B) Q
  have hN : (⊤ : Submodule C B) ≤ N ⊔ J • (⊤ : Submodule C B) := by
    unfold J
    rw [Ideal.smul_top_eq_map,he]
    intro y _
    obtain ⟨x,hc,hx⟩ := hs y
    refine Submodule.mem_sup.mpr ⟨x,?_,y-x,?_,by abel⟩
    · exact Submodule.mem_span_singleton.mpr ⟨⟨x,hc⟩,by rw [Algebra.smul_def,mul_one];rfl⟩
    · exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,hx,sub_self])
  letI : Module.Finite C B := Module.Finite.of_restrictScalars_finite ℤ C B
  obtain ⟨c,hc,hcs⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (Module.finite_def.mp (inferInstance : Module.Finite C B)) le_rfl hN
  refine ⟨(c : B),fun hc' => ?_,fun y => ?_⟩
  · have h : (c : B) - 1 ∈ Q := hc
    exact (Ideal.ne_top_iff_one Q).mp hQ.ne_top (by simpa using Q.sub_mem hc' h)
  · obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (hcs
      ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y,Submodule.mem_top,rfl⟩))
    rw [Algebra.smul_def,mul_one,Algebra.smul_def] at hr
    exact show (c : B)*y ∈ C from (show (r:B) = (c:B)*y from hr) ▸ r.property

variable [CharZero B] [Module.Free ℤ B]

set_option maxHeartbeats 850000 in
open scoped Classical in
/-- One generator works at the chosen prime even when the full order is
not monogenic. The residue field generator separates this prime from
its neighbors and a first-order perturbation generates its cotangent space. -/
lemma local_generator (Q : Ideal B) [hQm : Q.IsMaximal] (hQ : Q ≠ ⊥) :
    ∃ x c : B, c ∉ Q ∧ ∀ y : B, c * y ∈ Algebra.adjoin ℤ {x} := by
  letI := Ideal.finiteQuotientOfFreeOfNeBot Q hQ
  letI := Fintype.ofFinite (B ⧸ Q)
  let m := Fintype.card (B ⧸ Q)
  let n := m - 1
  have hm : 1 < m := Fintype.one_lt_card
  have hn : 0 < n := Nat.sub_pos_of_lt hm
  have hmQ : (m : B) ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast]
    exact FiniteField.cast_card_eq_zero _
  have hnQ : (n : B) ∉ Q := by
    intro h
    have e : (m:B) - n = 1 := by rw [show m = n+1 from (Nat.sub_add_cancel hm.le).symm];push_cast;ring
    exact (Ideal.ne_top_iff_one _).mp hQm.ne_top (e ▸ Q.sub_mem hmQ h)
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=(B ⧸ Q)ˣ)
  obtain ⟨a,ha,ha'⟩ := select_factor Q hQ (Nat.cast_ne_zero.mpr hm.ne_bot) (g : B ⧸ Q)
  obtain ⟨z,hz,hz'⟩ := change_lift Q hQ hnQ a
  let x := a*z
  let C := Algebra.adjoin ℤ ({x} : Set B)
  have hx : Ideal.Quotient.mk Q x = (g : B ⧸ Q) := by rw [show x = a*z from rfl,map_mul,hz,mul_one,ha]
  have hpow : x^n - 1 ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,map_pow,hx,sub_eq_zero]
    exact FiniteField.pow_card_sub_one_eq_one _ g.ne_zero
  refine ⟨x,descent_to_order Q C ?_ ?_⟩
  · let I := Ideal.map (algebraMap C B) (Ideal.comap (algebraMap C B) Q)
    have mem (t : B) (ht : t ∈ C) (ht' : t ∈ Q) : t ∈ I :=
      Ideal.mem_map_of_mem (algebraMap C B) (x:=⟨t,ht⟩) ht'
    have hp : x^n - 1 ∈ I :=
      mem _ (C.sub_mem (C.pow_mem (Algebra.self_mem_adjoin_singleton _ _) _) C.one_mem) hpow
    obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr (show I ≤ Q from Ideal.map_comap_le)
    suffices J = ⊤ by rw [show Ideal.map _ _ = I from rfl,hJ,this,Ideal.mul_top]
    by_contra hj
    obtain ⟨P,hP,hle⟩ := Ideal.exists_le_maximal J hj
    have hne : P ≠ Q := by
      rintro rfl
      exact hz' (show x^n-1 ∈ P^2 from
        (show I ≤ P^2 by rw [hJ,pow_two]; exact Ideal.mul_mono le_rfl hle) hp)
    have hIP : I ≤ P := (show I ≤ J by rw [hJ];exact Ideal.mul_le_left).trans hle
    have haP := ha' P hP (hIP (mem _ (C.natCast_mem m) hmQ)) hne
    have hxp : x^n ∈ P := (hP.isPrime.pow_mem_iff_mem n hn).mpr (P.mul_mem_right z haP)
    exact (Ideal.ne_top_iff_one _).mp hP.ne_top (by simpa using P.sub_mem hxp (hIP hp))
  · intro y
    by_cases h : Ideal.Quotient.mk Q y = 0
    · exact ⟨0,C.zero_mem,by rw [map_zero,h]⟩
    obtain ⟨k,hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 _ h))
    exact ⟨x^k,C.pow_mem (Algebra.self_mem_adjoin_singleton _ _) _,
      by rw [map_pow,hx]; rw [← Units.val_pow_eq_pow_val]; exact congrArg Units.val hk⟩

end

end NumberField.Different
