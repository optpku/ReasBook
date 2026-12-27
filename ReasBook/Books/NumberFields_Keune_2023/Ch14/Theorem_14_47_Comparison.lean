/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Descent
public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Transfer

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open IntermediateField
variable {V W : Type u} [Field V] [Field W] [NumberField V] [NumberField W]
  [Algebra K V] [Algebra K W] [Algebra V W] [IsScalarTower K V W]
  [FiniteDimensional K V] [FiniteDimensional K W] [IsAbelianGalois K V]
  [IsAbelianGalois K W] [Algebra L V] [IsScalarTower K L V] [FiniteDimensional L V]

def identifies (m : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (ρ : Gal(W/K)) (x : m.coprimeSubgroup) : Prop :=
  let E := fixedField (Subgroup.zpowers ρ)
  ∃ w : Modulus E, ∀ b : w.coprimeSubgroup, (full E W b.val).restrictScalars K = ρ →
    ∃ y : m.coprimeSubgroup, relNorm K E b.val = y.val ∧
      QuotientGroup.mk' (m.relativeRaySubgroup L) y = QuotientGroup.mk' (m.relativeRaySubgroup L) x

set_option maxHeartbeats 2000000 in
lemma unique_class (m : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (ρ : Gal(W/K)) (x y : m.coprimeSubgroup)
    (hx : identifies m L ρ x) (hy : identifies m L ρ y) :
    QuotientGroup.mk' (m.relativeRaySubgroup L) x =
      QuotientGroup.mk' (m.relativeRaySubgroup L) y := by
  let E := fixedField (Subgroup.zpowers ρ)
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := ramified_level E W
  let d : Modulus E := c ⊔ (a ⊔ b)
  have hρ : ρ ∈ E.fixingSubgroup := by
    unfold E
    rw [fixingSubgroup_fixedField]
    exact Subgroup.mem_zpowers _
  let τ := E.fixingSubgroupEquiv ⟨ρ,hρ⟩
  obtain ⟨z,hz⟩ := full_surj d (enlarge le_sup_left hc) τ
  have h : (full E W z.val).restrictScalars K = ρ := by rw [hz];rfl
  obtain ⟨u,hu,hu'⟩ := ha ⟨z.val,coprimeSubgroup_le ((le_iff_dvd a d).mp
    (le_sup_left.trans le_sup_right)) z.property⟩ h
  obtain ⟨v,hv,hv'⟩ := hb ⟨z.val,coprimeSubgroup_le ((le_iff_dvd b d).mp
    (le_sup_right.trans le_sup_right)) z.property⟩ h
  have e : u = v := Subtype.ext (hu.symm.trans hv)
  exact hu'.symm.trans ((congrArg (QuotientGroup.mk' (m.relativeRaySubgroup L)) e).trans hv')

set_option maxHeartbeats 2000000 in
lemma identify (m : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [Algebra L V] [IsScalarTower K L V] [FiniteDimensional L V]
    (ρ : Gal(W/K)) (F : IntermediateField K V) (n : Modulus F)
    (hm : m.induce F ≤ n) (hn : n.IsArtinMapFor V (full F V))
    (a : n.coprimeSubgroup) (x : m.coprimeSubgroup)
    (ha : relNorm K F a.val = x.val)
    (he : (full F V a.val).restrictScalars K = AlgEquiv.restrictNormalHom V ρ) :
    identifies m L ρ x := by
  let E := fixedField (Subgroup.zpowers ρ)
  letI : IsScalarTower F V W := IsScalarTower.of_algebraMap_eq (R := F) (S := V) (A := W) fun _ => rfl
  letI : IsScalarTower K F W := IsScalarTower.of_algebraMap_eq (R := K) (S := F) (A := W) fun z =>
    (IsScalarTower.algebraMap_apply K V W z).trans
      (congrArg (algebraMap V W) (IsScalarTower.algebraMap_apply K F V z))
  have hf (z : F) : ρ (algebraMap F W z) = algebraMap F W z := by
    change ρ (algebraMap V W (z : V)) = algebraMap V W (z : V)
    rw [← ρ.restrictNormal_commutes V (z:V)]
    have hh : ρ.restrictNormal V = (full F V a.val).restrictScalars K := he.symm
    rw [hh]
    exact congrArg (algebraMap V W) ((full F V a.val).commutes z)
  have hi (z : F) : algebraMap F W z ∈ E := by
    apply (mem_fixedField_iff _ _).mpr
    intro σ hσ
    obtain ⟨j,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hσ
    clear hσ
    induction j with
    | zero => rfl
    | succ j ih =>
      change (ρ ^ (j+1)) (algebraMap F W z) = _
      rw [pow_succ,AlgEquiv.mul_apply,hf]
      exact ih
  let i : F →+* E := (algebraMap F W).codRestrict E hi
  letI : Algebra F E := i.toAlgebra
  letI : IsScalarTower F E W := IsScalarTower.of_algebraMap_eq (R := F) (S := E) (A := W) fun _ => rfl
  letI : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq (R := K) (S := F) (A := E) fun z =>
    Subtype.ext (IsScalarTower.algebraMap_apply K F W z)
  letI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite K F E
  obtain ⟨w,hw⟩ := lift_artin (F := E) (M := W) n hn.1.1
  refine ⟨w,fun b hb => ?_⟩
  obtain ⟨hc,hd⟩ := hw b.val b.property
  let c : n.coprimeSubgroup := ⟨_,hc⟩
  let y : m.coprimeSubgroup := ⟨relNorm K F c.val,relNorm_mem_coprimeSubgroup m
    (coprimeSubgroup_le ((le_iff_dvd _ _).mp hm) hc)⟩
  refine ⟨y,relNorm_tower K F E b.val,compare_norms m L n hm hn c a y x rfl ha ?_⟩
  apply AlgEquiv.restrictScalars_injective K
  rw [he]
  change (full F V (relNorm F E b.val)).restrictScalars K = _
  rw [hd]
  ext z
  apply (algebraMap V W).injective
  refine (((full E W b.val).restrictScalars F).restrictNormal_commutes V z).trans ?_
  exact (DFunLike.congr_fun hb (algebraMap V W z)).trans (ρ.restrictNormal_commutes V z).symm
end NumberField.NFReciprocity
