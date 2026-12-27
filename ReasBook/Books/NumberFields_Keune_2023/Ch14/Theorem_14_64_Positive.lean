/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Corollary_14_60_Correspondence

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFWeber
open Modulus NFChange ArtinAtModulus NFReciprocity
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma span_norm (I : Ideal (𝓞 ℚ)) (hi : I ≠ ⊥) : Ideal.span {(I.absNorm : 𝓞 ℚ)} = I := by
    have hp := (Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr hi)).ne'
    obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_singleton_absNorm_le I)
    have hn := congrArg Ideal.absNorm hJ
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,Module.finrank_self,pow_one,map_mul] at hn
    have h1 : J.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp)
      (hn.symm.trans (Nat.mul_one _).symm)
    rw [Ideal.absNorm_eq_one_iff.mp h1,← Ideal.one_eq_top,mul_one] at hJ
    exact hJ

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma principal (p : HeightOneSpectrum (𝓞 ℚ)) (hp : p.asIdeal.absNorm ≠ 0) :
    HeightOneSpectrum.primeIdealUnit ℚ p =
      toPrincipalIdeal (𝓞 ℚ) ℚ (Units.mk0 (p.asIdeal.absNorm : ℚ) (Nat.cast_ne_zero.mpr hp)) := by
  let a := p.asIdeal.absNorm
  have he : Ideal.span {(a : 𝓞 ℚ)} = p.asIdeal := by
    exact span_norm p.asIdeal p.ne_bot
  apply Units.ext
  rw [coe_toPrincipalIdeal]
  change (p.asIdeal : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (a : ℚ)
  conv => lhs; rw [← he,FractionalIdeal.coeIdeal_span_singleton,map_natCast]

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma positive_ray (m : Modulus ℚ) (a : ℕ) (ha : a ≠ 0)
    (h : a ≡ 1 [MOD m.finitePart.absNorm]) :
    Units.mk0 (a : ℚ) (Nat.cast_ne_zero.mpr ha) ∈ m.oneModSubgroup := by
  have hd : m.finitePart.absNorm ∣ a - 1 := (Nat.modEq_iff_dvd' (Nat.pos_of_ne_zero ha)).mp h.symm
  obtain ⟨b,hb⟩ := hd
  have hmem : (a : 𝓞 ℚ) - 1 ∈ m.finitePart := by
    rw [← Nat.cast_one (R := 𝓞 ℚ),← Nat.cast_sub (Nat.pos_of_ne_zero ha),hb,Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  constructor
  · intro p hp
    have hi := (mem_finitePart_iff_valuations m _).mp hmem p hp
    rw [← p.valuation_of_algebraMap (K := ℚ)] at hi
    simpa using hi
  · intro v hv hr
    change 0 < v.embedding_of_isReal hr (a : ℚ)
    rw [map_natCast]
    exact_mod_cast Nat.pos_of_ne_zero ha

open scoped Classical in
lemma finite_closed {G : Type} [Group G] [Finite G] (S : Submonoid G) :
    ∃ H : Subgroup G, ∀ σ, σ ∈ H ↔ σ ∈ S := by
  refine ⟨{S with inv_mem' := ?_}, fun _ => Iff.rfl⟩
  intro σ hσ
  obtain ⟨j,hj⟩ := mem_powers_iff_mem_zpowers.mpr
    ((Subgroup.zpowers σ).inv_mem (Subgroup.mem_zpowers σ))
  exact hj ▸ S.pow_mem hσ j
end NumberField.NFWeber
