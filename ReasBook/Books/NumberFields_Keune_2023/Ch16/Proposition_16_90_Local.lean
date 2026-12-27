/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Completion
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public noncomputable section
universe u
open scoped WithZero
open IsDedekindDomain
namespace GaussianInt.Quartic
set_option backward.isDefEq.respectTransparency false
local notation "ℓ" => NumberField.gaussianLambda
local notation "ι₄" => (Zsqrtd.sqrtd : GaussianInt)

open IsLocalRing

@[implicit_reducible]
def lambdaRelation : ValuativeRel LambdaField := ValuativeRel.ofValuation Λv
attribute [scoped instance] lambdaRelation

lemma lambdaCompatible : Λv.Compatible := Valuation.Compatible.ofValuation Λv
attribute [scoped instance] lambdaCompatible

lemma residue_finite : Finite (ResidueField ΛO) :=
  (Nat.card_pos_iff.mp (by rw [residue_two]; decide : 0 < Nat.card (ResidueField ΛO))).2
attribute [scoped instance] residue_finite

lemma lambda_local : IsNonarchimedeanLocalField LambdaField := by
  haveI : IsValuativeTopology LambdaField :=
    IsValuativeTopology.of_mem_nhds_iff_vle Λv Valued.mem_nhds
  haveI : ValuativeRel.IsNontrivial LambdaField :=
    (ValuativeRel.isNontrivial_iff_isNontrivial Λv).mpr inferInstance
  letI : Λv.RankOne := Valuation.IsRankOneDiscrete.rankOne Λv (e := 2) (by norm_num)
  have hc : CompactSpace ΛO :=
    (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := LambdaField) (Γ₀ := ℤᵐ⁰)).mpr
      ⟨(Valued.isClosed_valuationSubring LambdaField).isComplete.completeSpace_coe,
        inferInstanceAs (IsDiscreteValuationRing ΛO),residue_finite⟩
  have hi : IsCompact (ΛO : Set LambdaField) := isCompact_iff_compactSpace.mpr hc
  haveI : LocallyCompactSpace LambdaField :=
    IsCompact.locallyCompactSpace_of_mem_nhds_of_addGroup hi
      ((Valued.isOpen_valuationSubring LambdaField).mem_nhds ΛO.zero_mem)
  exact {}
attribute [scoped instance] lambda_local

lemma residue_char : CharP (ResidueField ΛO) 2 := by
  have h : (2:ResidueField ΛO) = 0 := by
    have t := (integer_zero 2).mpr (by rw [lambda_dvd]; decide)
    rw [map_ofNat, map_ofNat] at t
    exact t
  exact (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr (by simpa only [Nat.cast_ofNat] using h)
attribute [scoped instance] residue_char

lemma two_value : Λv (2:LambdaField) = WithZero.exp (-1 : ℤ)^2 := by
  have hi : Λv (emb ι₄) = 1 := by
    rw [emb_val,HeightOneSpectrum.intValuation_eq_one_iff]
    intro h
    exact (by rw [lambda_dvd]; decide : ¬ℓ ∣ ι₄) (Ideal.mem_span_singleton.mp h)
  have he := congrArg (fun x => Λv (emb x))
    (show ℓ^2 = 2 * ι₄ by decide)
  rw [map_pow,map_pow,map_mul,map_mul,map_ofNat,hi,mul_one,lambda_value] at he
  exact he.symm

lemma primitive_i : IsPrimitiveRoot ι₄ 4 := by
  refine ⟨by decide,fun k hk => ?_⟩
  have h : ι₄ ^ (k%4) = 1 := by
    have h4 : ι₄^4 = 1 := by decide
    calc
      ι₄ ^ (k%4) = ι₄ ^ (k%4) * (ι₄ ^ 4) ^ (k/4) := by rw [h4,one_pow,mul_one]
      _ = 1 := by rw [← pow_mul,← pow_add,Nat.mod_add_div,hk]
  have ht : k%4 = 0 ∨ k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rcases ht with ht|ht|ht|ht
  · exact ht
  · rw [ht] at h; exact False.elim ((by decide : ι₄^1 ≠ 1) h)
  · rw [ht] at h; exact False.elim ((by decide : ι₄^2 ≠ 1) h)
  · rw [ht] at h; exact False.elim ((by decide : ι₄^3 ≠ 1) h)

lemma primitive_emb : IsPrimitiveRoot (emb ι₄) 4 := primitive_i.map_of_injective emb_injective

end GaussianInt.Quartic
