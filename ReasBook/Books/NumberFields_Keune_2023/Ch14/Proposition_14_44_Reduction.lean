/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Proposition_14_44_Restriction
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFCyclo
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsAbelianGalois K L] {n : ℕ}

set_option maxHeartbeats 1600000 in
lemma distinct (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (n : 𝓞 L) ∉ Q)
    (a b : 𝓞 L) (ha : a ^ n = 1) (hb : b ^ n = 1) (he : a - b ∈ Q) : a = b := by
  by_contra h
  have hs := geom_sum₂_mul a b n
  rw [ha,hb,sub_self] at hs
  have hz := (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr h)
  let f := Ideal.Quotient.mk Q
  have hf : f a = f b := Ideal.Quotient.eq.mpr he
  have hn : (n : (𝓞 L) ⧸ Q) ≠ 0 := by
    rw [← map_natCast f]
    exact fun e => hQ (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have h0 : n ≠ 0 := fun e => hQ (by simp [e])
  have hy : f b ≠ 0 := by
    intro h'
    have hh := congrArg f hb
    rw [map_pow,h',zero_pow h0,map_one] at hh
    exact zero_ne_one hh
  have ht := congrArg f hz
  simp only [map_sum,map_mul,map_pow,map_zero,hf,geom_sum₂_self] at ht
  exact mul_ne_zero hn (pow_ne_zero _ hy) ht

set_option maxHeartbeats 1600000 in
lemma no_inertia [IsCyclotomicExtension {n} K L] (hn : n ≠ 0)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (n : 𝓞 L) ∉ Q) :
    Q.inertia Gal(L/K) = ⊥ := by
  letI : NeZero n := ⟨hn⟩
  apply eq_bot_iff.mpr
  intro σ hσ
  apply Subgroup.mem_bot.mpr
  apply IsCyclotomicExtension.algEquiv_eq_of_apply_eq (S := {n})
  intro m hm _
  have hmn : m = n := hm
  subst m
  have h := IsCyclotomicExtension.zeta_spec n K L
  let a := h.toInteger
  have ha : a ^ n = 1 := h.toInteger_isPrimitiveRoot.pow_eq_one
  have he := distinct Q hQ (σ • a) a (by rw [← smul_pow',ha,smul_one]) ha (hσ a)
  exact ⟨_,h,congrArg (fun x : 𝓞 L => (x:L)) he⟩

set_option maxHeartbeats 1600000 in
lemma unramified [IsCyclotomicExtension {n} K L] (hn : n ≠ 0)
    (p : HeightOneSpectrum (𝓞 K)) (hp : (n : 𝓞 K) ∉ p.asIdeal) :
    Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  letI := p.isMaximal
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro Q hQ h
  letI : Q.LiesOver p.asIdeal := h
  have hq : (n : 𝓞 L) ∉ Q := by
    intro he
    apply hp
    rw [h.over]
    exact Ideal.mem_comap.mpr (by rw [map_natCast];exact he)
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(L/K),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p.asIdeal Q,no_inertia hn Q hq]
  simp

set_option maxHeartbeats 1600000 in
lemma frob_power [IsCyclotomicExtension {n} K L] (hn : n ≠ 0)
    (p : HeightOneSpectrum (𝓞 K)) (hp : (n : 𝓞 K) ∉ p.asIdeal)
    (x : 𝓞 L) (hx : x ^ n = 1) :
    full K L (HeightOneSpectrum.primeIdealUnit K p) • x = x ^ p.asIdeal.absNorm := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  letI := p.isMaximal
  obtain ⟨q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) p.asIdeal
  letI : Finite ((𝓞 L) ⧸ q.val) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q.val)
  have hu : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal := unramified hn p hp
  have h := (show q.val.LiesOver p.asIdeal from inferInstance).over
  have hq : (n : 𝓞 L) ∉ q.val := by
    intro he
    apply hp
    rw [h]
    exact Ideal.mem_comap.mpr (by rw [map_natCast];exact he)
  rw [prime p hu q]
  apply distinct q.val hq
  · rw [← smul_pow',hx,smul_one]
  · rw [← pow_mul,mul_comm,pow_mul,hx,one_pow]
  · have he := (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) q.val) x
    have hc := congrArg (fun I : Ideal (𝓞 K) => Nat.card ((𝓞 K) ⧸ I)) h
    rw [Ideal.absNorm_apply]
    change _ - x ^ Nat.card ((𝓞 K) ⧸ p.asIdeal) ∈ q.val
    rw [hc]
    exact he
end NumberField.NFCyclo
