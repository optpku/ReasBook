/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Adjoin

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open IntermediateField
variable {V : Type u} [Field V] [NumberField V] [Algebra K V] [FiniteDimensional K V]
  [IsAbelianGalois K V] [Algebra L V] [IsScalarTower K L V] [IsAbelianGalois K L]

set_option maxHeartbeats 6000000 in
lemma fixed_cyclo {n : ℕ} [NeZero n] {x : V} (hx : IsPrimitiveRoot x n)
    (δ : Gal(V/K)) (h : ∀ g ∈ Subgroup.zpowers δ, g x = x → g = 1) :
    IsCyclotomicExtension {n} (fixedField (Subgroup.zpowers δ)) V := by
  let F := fixedField (Subgroup.zpowers δ)
  have ht : F ⊔ K⟮x⟯ = ⊤ := by
    have he : (F ⊔ K⟮x⟯).fixingSubgroup = ⊥ := by
      rw [fixingSubgroup_sup,show F.fixingSubgroup = Subgroup.zpowers δ from
        fixingSubgroup_fixedField _]
      apply eq_bot_iff.mpr
      intro g hg
      exact Subgroup.mem_bot.mpr (h g hg.1 ((mem_fixingSubgroup_iff _ _).mp hg.2 x
        (mem_adjoin_simple_self K x)))
    rw [← IsGalois.fixedField_fixingSubgroup (F ⊔ K⟮x⟯),he,fixedField_bot]
  have hb : F⟮x⟯ = ⊤ := by
    apply restrictScalars_injective K
    rw [restrictScalars_adjoin_eq_sup,ht,restrictScalars_top]
  apply (IsCyclotomicExtension.iff_singleton n F V).mpr
  refine ⟨⟨x,hx⟩,fun z => ?_⟩
  have hz : z ∈ (F⟮x⟯).toSubalgebra := by rw [hb];trivial
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic ((IsIntegral.of_finite F x).isAlgebraic)] at hz
  apply (Algebra.adjoin_mono (R := F) (s := {x}) (Set.singleton_subset_iff.mpr hx.pow_eq_one))
  exact hz

set_option maxHeartbeats 6000000 in
lemma diagonal_cyclo {n : ℕ} [NeZero n] {x : V} (hx : IsPrimitiveRoot x n)
    (ht : K⟮x⟯ ⊔ (IsScalarTower.toAlgHom K L V).fieldRange = ⊤)
    (δ : Gal(V/K)) (N : ℕ) (hδ : δ x = x ^ N)
    (hd : Module.finrank K L ∣ orderOf (N : ZMod n)) :
    IsCyclotomicExtension {n} (fixedField (Subgroup.zpowers δ)) V := by
  letI := hx.intermediateField_adjoin_isCyclotomicExtension K
  apply fixed_cyclo hx
  intro g hg he
  obtain ⟨t,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hg
  have he' (j : ℕ) : (δ ^ j) x = x ^ (N ^ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,AlgEquiv.mul_apply,hδ,map_pow,ih,← pow_mul,pow_succ]
  have hpow : x ^ (N ^ t) = x ^ 1 := (he' t).symm.trans (he.trans (pow_one _).symm)
  have ho : orderOf (N : ZMod n) ∣ t := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    have hf : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,NeZero.pos n,hx.pow_eq_one⟩
    have hm := hf.pow_eq_pow_iff_modEq.mp hpow
    rw [← hx.eq_orderOf] at hm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ n).mpr hm
  apply detect K⟮x⟯ ht
  · rw [← MonoidHom.mem_ker,IntermediateField.restrictNormalHom_ker]
    have hh : K⟮x⟯ ≤ fixedField (Subgroup.zpowers (δ ^ t)) := by
      apply adjoin_simple_le_iff.mpr
      rw [mem_fixedField_iff]
      intro σ hσ
      obtain ⟨k,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hσ
      clear hσ
      induction k with
      | zero => rfl
      | succ k ih =>
        change ((δ ^ t) ^ (k+1)) x = x
        rw [pow_succ,AlgEquiv.mul_apply,he]
        exact ih
    exact (IntermediateField.le_iff_le _ _).mp hh (Subgroup.mem_zpowers _)
  · rw [map_pow]
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact dvd_trans (orderOf_dvd_natCard _) (by rw [IsGalois.card_aut_eq_finrank]; exact dvd_trans hd ho)
end NumberField.NFReciprocity
