/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Proposition_20_48
public import NumberFields_Keune_2023.Ch20.Proposition_20_35
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Theorem 20.29 · Keune, *Number Fields* -/

@[expose] public section

universe u

namespace NumberField

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
/-- Preimages under the continuous global reciprocity map give an
order isomorphism between the open subgroups of Gal(Kᵃᵇ/K) and C(K). -/
theorem exists_ideleGlobalReciprocity_openSubgroup_orderIso
    {K : Type u} [Field K] [NumberField K] (e : GlobalArtinIsomorphism K)
    (he : letI := rayLimitTopology K; Continuous e.toMulEquiv) :
    ∃ c : OpenSubgroup (maximalAbelianExtension K ≃ₐ[K] maximalAbelianExtension K) ≃o
        OpenSubgroup (IdeleClassGroup K),
      ∀ H, (c H : Subgroup _) = (H : Subgroup _).comap (ideleGlobalReciprocity e) := by
  -- Integrality here follows directly from the ambient algebraic closure.
  letI : Algebra.IsIntegral K (maximalAbelianExtension K) :=
    Algebra.IsIntegral.tower_bot (AlgebraicClosure K)
  let f := ideleGlobalReciprocity e
  have hc : Continuous f := continuous_ideleGlobalReciprocity e he
  have hs : Function.Surjective f := ideleGlobalReciprocity_surjective e
  letI := compactSpace_ideleClassGroupNormKernel K
  let g := f.comp (ideleClassGroupNormKernel K).subtype
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨a,ha⟩ := ideleClassToRayLimit_surjective_on_normKernel K (e.toMulEquiv.symm y)
    refine ⟨a,?_⟩
    change e.toMulEquiv (ideleClassToRayLimit K a.val) = y
    change ideleClassToRayLimit K a.val = _ at ha
    rw [ha,MulEquiv.apply_symm_apply]
  have hgc : Continuous g := hc.comp continuous_subtype_val
  have hq := hgc.isClosedMap.isQuotientMap hgc hg
  have hker (U : OpenSubgroup (IdeleClassGroup K)) : f.ker ≤ U.toSubgroup := by
    let π := IdeleClassGroup.mk K
    let H := U.toSubgroup.comap π
    have ho : IsOpen (H : Set (IdeleGroup K)) :=
      U.isOpen'.preimage (show Continuous π from QuotientGroup.continuous_mk)
    obtain ⟨m,hm⟩ := (isOpen_ideleSubgroup_iff_exists_rayIdeleSubgroup K H).mp ho
    intro x hx
    obtain ⟨a,rfl⟩ := IdeleClassGroup.mk_surjective K x
    have hL : ideleClassToRayLimit K (π a) = 1 :=
      (map_eq_one_iff e.toMulEquiv e.toMulEquiv.injective).mp hx
    have hma := congrArg (fun y : Modulus.rayClassLimit K => y.val m) hL
    have hpr : principalIdeleSubgroup K ≤ H := by
      rintro _ ⟨b,rfl⟩
      change IdeleClassGroup.mk K (principalIdele K b) ∈ U
      rw [IdeleClassGroup.mk_principalIdele]
      exact U.one_mem
    exact (sup_le hpr hm) ((m.ideleClassToRay_eq_one a).mp hma)
  let d : OpenSubgroup (IdeleClassGroup K) →
      OpenSubgroup (maximalAbelianExtension K ≃ₐ[K] maximalAbelianExtension K) :=
    fun U => ⟨U.toSubgroup.map f, by
      apply hq.isCoinducing.isOpen_preimage.mp
      change IsOpen (Subtype.val ⁻¹' (↑((U.toSubgroup.map f).comap f) : Set (IdeleClassGroup K)) :
        Set (ideleClassGroupNormKernel K))
      rw [Subgroup.comap_map_eq_self (hker U)]
      exact U.isOpen'.preimage continuous_subtype_val⟩
  refine ⟨{ toFun := OpenSubgroup.comap f hc
            invFun := d
            left_inv := ?_
            right_inv := ?_
            map_rel_iff' := ?_ },fun _ => rfl⟩
  · intro H
    apply OpenSubgroup.ext
    intro x
    change x ∈ (H.toSubgroup.comap f).map f ↔ x ∈ H.toSubgroup
    rw [Subgroup.map_comap_eq_self_of_surjective hs]
  · intro U
    apply OpenSubgroup.ext
    intro x
    change x ∈ (U.toSubgroup.map f).comap f ↔ x ∈ U.toSubgroup
    rw [Subgroup.comap_map_eq_self (hker U)]
  · intro H H'
    constructor
    · intro h y hy
      obtain ⟨x,rfl⟩ := hs y
      exact h (show x ∈ H.toSubgroup.comap f from hy)
    · intro h x hx
      exact h (show f x ∈ H from hx)

end NumberField
