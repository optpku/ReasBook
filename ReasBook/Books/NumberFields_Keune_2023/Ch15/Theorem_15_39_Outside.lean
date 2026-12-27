/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_35_SIdealClassGroup
public import NumberFields_Keune_2023.Ch14.Theorem_14_39_RayBound
public import NumberFields_Keune_2023.Ch13.Proposition_13_32_ResidueClassGroup
public import Mathlib.RingTheory.Localization.AsSubring

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
namespace NumberField.NFExist
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    {S : Set (HeightOneSpectrum (𝓞 K))} {n : ℕ}

open NFHasse FractionalIdeal

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma extended_le (p : HeightOneSpectrum (𝓞 K)) (hp : p ∉ S)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {x : K}
    (hx : x ∈ FractionalIdeal.extendedHom (A := 𝓞 K) (K := K) K (Set.integer S K) I.val) :
    p.valuation K x ≤ WithZero.exp (-(count K p I.val)) := by
  let B := Set.integer S K
  let h : (𝓞 K)⁰ ≤ Submonoid.comap (algebraMap (𝓞 K) B) B⁰ :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
  have hid : IsLocalization.map (S := K) K (algebraMap (𝓞 K) B) h = RingHom.id K := by
    apply IsLocalization.ringHom_ext (𝓞 K)⁰
    ext1 y
    exact IsLocalization.map_eq h y
  have hmem := (FractionalIdeal.mem_extended_iff K h I.val x).mp hx
  rw [hid] at hmem
  clear hx
  induction hmem using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨z,hz,rfl⟩ := hz
    change p.valuation K z ≤ _
    by_cases h0 : z = 0
    · simp [h0]
    let a := Units.mk0 z h0
    change p.valuation K (a : K) ≤ _
    rw [valuation_toPrincipalIdeal,WithZero.exp_le_exp,neg_le_neg_iff]
    apply FractionalIdeal.count_mono K p (Units.ne_zero _)
    rw [coe_toPrincipalIdeal]
    exact spanSingleton_le_iff_mem.mpr hz
  | zero => simp
  | add z y _ _ hz hy => exact le_trans ((p.valuation K).map_add _ _) (max_le hz hy)
  | smul b z _ hz =>
    change p.valuation K ((b : K) * z) ≤ _
    rw [map_mul]
    exact (mul_le_of_le_one_left' (b.property p hp)).trans hz

set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma outside_principal (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hCl : Subsingleton (SIdealClassGroup K (s : Set (HeightOneSpectrum (𝓞 K)))))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ∃ a : Kˣ, outside s I = divisor s a := by
  let B := Set.integer (s : Set (HeightOneSpectrum (𝓞 K))) K
  let f := Units.map (FractionalIdeal.extendedHom (A := 𝓞 K) (K := K) K B).toMonoidHom
  have hQ : Subsingleton ((FractionalIdeal B⁰ K)ˣ ⧸ (toPrincipalIdeal B K).range) :=
    (ClassGroup.equiv (R := B) K).symm.injective.subsingleton
  obtain ⟨a,ha⟩ : f I ∈ (toPrincipalIdeal B K).range :=
    QuotientGroup.eq_one_iff _ |>.mp (Subsingleton.elim _ _)
  have lower : ∀ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∀ b : Kˣ,
      toPrincipalIdeal B K b = f J → ∀ p ∉ s,
      count K p J.val ≤ count K p (toPrincipalIdeal (𝓞 K) K b).val := by
    intro J b h p hp
    have hb : (b : K) ∈ (f J).val := by
      rw [← h,coe_toPrincipalIdeal]
      exact mem_spanSingleton_self _ _
    have hle := extended_le (S := (s : Set (HeightOneSpectrum (𝓞 K)))) p hp J (x := (b : K)) hb
    rwa [valuation_toPrincipalIdeal,WithZero.exp_le_exp,neg_le_neg_iff] at hle
  refine ⟨a,?_⟩
  apply (FractionalIdeal.countEquiv K).injective
  apply Multiplicative.toAdd.injective
  ext p
  rw [FractionalIdeal.countEquiv_apply,FractionalIdeal.countEquiv_apply,divisor,
    MonoidHom.comp_apply,outside_count,outside_count]
  by_cases hp : p ∉ s
  · rw [if_pos hp,if_pos hp]
    refine le_antisymm (lower I a ha p hp) ?_
    have h := lower I⁻¹ a⁻¹ (by rw [map_inv,ha,map_inv]) p hp
    rwa [map_inv,Units.val_inv_eq_inv_val,Units.val_inv_eq_inv_val,
      count_inv,count_inv,neg_le_neg_iff] at h
  · rw [if_neg hp,if_neg hp]

end NumberField.NFExist
