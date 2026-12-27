/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

noncomputable section

universe u

open scoped NumberField

theorem rootsOfUnityMapQuot_injective
    {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭.IsMaximal) (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭) :
    Function.Injective (Ideal.rootsOfUnityMapQuot 𝔭 n) := by
  letI : Field (𝓞 K ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  letI : Fintype (𝓞 K ⧸ 𝔭) := Fintype.ofFinite (𝓞 K ⧸ 𝔭)
  let p := ringChar (𝓞 K ⧸ 𝔭)
  have hnd : ¬ p ∣ n := by
    intro hn
    apply h𝔭n
    rw [Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact (CharP.cast_eq_zero_iff (𝓞 K ⧸ 𝔭) p n).mpr hn
  obtain ⟨k, hp, hcard⟩ := FiniteField.card (𝓞 K ⧸ 𝔭) p
  apply Ideal.rootsOfUnityMapQuot_injective n
  · exact fun h ↦ h𝔭.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  · change (Nat.card (𝓞 K ⧸ 𝔭)).Coprime n
    rw [Nat.card_eq_fintype_card, hcard]
    exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left _

theorem quotient_mk_ne_one_of_mem_rootsOfUnity
    {K : Type u} [Field K] [CharZero K] [NumberField K] {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭.IsMaximal) (h𝔭n : ¬ Ideal.span {(n : 𝓞 K)} ≤ 𝔭)
    {ξ : (𝓞 K)ˣ} (hξ : ξ ∈ rootsOfUnity n (𝓞 K)) (hξ1 : ξ ≠ 1) :
    Ideal.Quotient.mk 𝔭 ξ ≠ 1 := by
  intro h
  have hmap : Ideal.rootsOfUnityMapQuot 𝔭 n ⟨ξ, hξ⟩ =
      Ideal.rootsOfUnityMapQuot 𝔭 n 1 := by
    rw [map_one]
    exact Units.ext h
  exact hξ1 (congrArg Subtype.val (rootsOfUnityMapQuot_injective hζ h𝔭 h𝔭n hmap))
