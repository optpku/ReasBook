/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Lemma_20_34_Openness
public import NumberFields_Keune_2023.Ch20.Remark_20_43
public import NumberFields_Keune_2023.Ch20.Exercise_20_23_RayClassImage
public import NumberFields_Keune_2023.Ch20.Remark_20_51_GlobalArtin

@[expose] public section

noncomputable section

namespace NumberField
open scoped NumberField WithZero Topology
open IsDedekindDomain
set_option backward.isDefEq.respectTransparency false

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The map C(K) → Cℓₘ(K) through the canonical comparison at m. -/
def Modulus.ideleClassToRay (m : Modulus K) : NumberField.IdeleClassGroup K →* m.RayClassGroup :=
  (Classical.choose (existsUnique_ideleModulus_mulEquiv_rayClassGroup m).exists).toMonoidHom.comp
    (ideleClassGroupToModulus m)

/-- The comparison sends a congruence idèle to the class of its fractional ideal. -/
theorem Modulus.ideleClassToRay_mk (m : Modulus K) (a : m.oneModIdeleSubgroup) :
    m.ideleClassToRay (NumberField.IdeleClassGroup.mk K a.val) =
      Modulus.RayClassGroup.mk m (m.ideleToIdealMap a) := by
  exact (Classical.choose_spec (existsUnique_ideleModulus_mulEquiv_rayClassGroup m).exists) a

lemma Modulus.ideleClassToRay_surjective (m : Modulus K) : Function.Surjective m.ideleClassToRay := by
  intro y
  obtain ⟨I,rfl⟩ := Modulus.RayClassGroup.mk_surjective m y
  obtain ⟨a,rfl⟩ := m.ideleToIdealMap_surjective I
  exact ⟨NumberField.IdeleClassGroup.mk K a.val,m.ideleClassToRay_mk a⟩

lemma Modulus.ideleClassToRay_eq_one (m : Modulus K) (a : IdeleGroup K) :
    m.ideleClassToRay (NumberField.IdeleClassGroup.mk K a) = 1 ↔
      a ∈ principalIdeleSubgroup K ⊔ m.rayIdeleSubgroup := by
  let e := Classical.choose (existsUnique_ideleModulus_mulEquiv_rayClassGroup m).exists
  change e (Modulus.IdeleClassGroup.mk m a) = 1 ↔ _
  rw [map_eq_one_iff e e.injective]
  exact QuotientGroup.eq_one_iff _

set_option maxHeartbeats 1050000 in
lemma Modulus.congruence_mono {m n : Modulus K} (h : m ≤ n) :
    n.oneModIdeleSubgroup ≤ m.oneModIdeleSubgroup := by
  intro x hx
  obtain ⟨hf,hi⟩ := (Modulus.mem_oneModIdeleSubgroup_iff n).mp hx
  refine (Modulus.mem_oneModIdeleSubgroup_iff m).mpr ⟨?_,fun v hv => hi v (h.2 hv)⟩
  intro p hp
  let P := Associates.mk p.asIdeal
  have hP : Irreducible P := Associates.irreducible_mk.mpr p.irreducible
  have hm := Associates.mk_ne_zero.mpr m.finitePart_ne_bot
  have hn := Associates.mk_ne_zero.mpr n.finitePart_ne_bot
  have hmn := Associates.mk_le_mk_iff_dvd.mpr h.1
  have hpow : P ^ m.finiteExponent p ≤ Associates.mk m.finitePart :=
    (Associates.prime_pow_dvd_iff_le hm hP).mpr le_rfl
  have hle : m.finiteExponent p ≤ n.finiteExponent p :=
    (Associates.prime_pow_dvd_iff_le hn hP).mp (hpow.trans hmn)
  exact (hf p (hp.trans_le hle)).trans (WithZero.exp_le_exp.mpr (by omega))

lemma Modulus.ideleClassToRay_transition {m n : Modulus K} (h : m ≤ n)
    (x : NumberField.IdeleClassGroup K) :
    Modulus.RayClassGroup.transition h (n.ideleClassToRay x) = m.ideleClassToRay x := by
  obtain ⟨a,ha⟩ := n.oneModIdeleSubgroup_mk_surjective x
  change NumberField.IdeleClassGroup.mk K a.val = x at ha
  subst x
  let b : m.oneModIdeleSubgroup := ⟨a.val,Modulus.congruence_mono h a.2⟩
  rw [n.ideleClassToRay_mk a,Modulus.RayClassGroup.transition_mk]
  exact (m.ideleClassToRay_mk b).symm

set_option maxHeartbeats 1050000 in
lemma Modulus.continuous_ideleClassToRay (m : Modulus K) [TopologicalSpace m.RayClassGroup] :
    Continuous m.ideleClassToRay := by
  have ho : IsOpen (m.ideleClassToRay.ker : Set (NumberField.IdeleClassGroup K)) := by
    apply (QuotientGroup.isQuotientMap_mk (principalIdeleSubgroup K)).isOpen_preimage.mp
    exact Subgroup.isOpen_of_mem_nhds (H:=m.ideleClassToRay.ker.comap (NumberField.IdeleClassGroup.mk K))
      (Filter.mem_of_superset (m.rayIdeleOpenSubgroup_isOpen.mem_nhds m.rayIdeleSubgroup.one_mem)
        (fun a ha => (m.ideleClassToRay_eq_one a).mpr ((show m.rayIdeleSubgroup ≤
          principalIdeleSubgroup K ⊔ m.rayIdeleSubgroup from le_sup_right) ha)))
  rw [continuous_iff_continuousAt]
  intro x
  refine continuousAt_const.congr (f:=fun _ => m.ideleClassToRay x) ?_
  have hc : Continuous fun y => x⁻¹*y := continuous_const.mul continuous_id
  filter_upwards [(ho.preimage hc).mem_nhds (x:=x) (by
    simp only [Set.mem_preimage,inv_mul_cancel]
    exact m.ideleClassToRay.ker.one_mem)] with y hy
  change m.ideleClassToRay (x⁻¹*y) = 1 at hy
  rwa [map_mul,map_inv,inv_mul_eq_one] at hy
set_option maxHeartbeats 1050000 in
/-- Taking all the ray class images gives the map into the inverse limit. -/
def ideleClassToRayLimit (K : Type u) [Field K] [NumberField K] :
    NumberField.IdeleClassGroup K →* Modulus.rayClassLimit K where
  toFun x := ⟨fun m => m.ideleClassToRay x, fun _ _ h => Modulus.ideleClassToRay_transition h x⟩
  map_one' := by
    apply Subtype.ext
    funext m
    exact map_one m.ideleClassToRay
  map_mul' x y := by
    apply Subtype.ext
    funext m
    exact map_mul m.ideleClassToRay x y

/-- The topology of the inverse limit is induced by the product of discrete ray class groups. -/
@[implicit_reducible]
def rayLimitTopology (K : Type u) [Field K] [NumberField K] :
    TopologicalSpace (Modulus.rayClassLimit K) :=
  letI : ∀ m : Modulus K, TopologicalSpace m.RayClassGroup := fun _ => ⊥
  inferInstance

/-- Global reciprocity is obtained by applying the Artin isomorphism to the compatible family. -/
def ideleGlobalReciprocity (e : GlobalArtinIsomorphism K) :
    NumberField.IdeleClassGroup K →* (maximalAbelianExtension K ≃ₐ[K] maximalAbelianExtension K) :=
  e.toMulEquiv.toMonoidHom.comp (ideleClassToRayLimit K)

theorem continuous_ideleClassToRayLimit (K : Type u) [Field K] [NumberField K] :
    letI := rayLimitTopology K
    Continuous (ideleClassToRayLimit K) := by
  letI : ∀ m : Modulus K, TopologicalSpace m.RayClassGroup := fun _ => ⊥
  exact (continuous_pi fun m => Modulus.continuous_ideleClassToRay m).subtype_mk
    (fun x => (ideleClassToRayLimit K x).property)

theorem continuous_ideleGlobalReciprocity (e : GlobalArtinIsomorphism K)
    (he : letI := rayLimitTopology K; Continuous e.toMulEquiv) :
    Continuous (ideleGlobalReciprocity e) := by
  letI := rayLimitTopology K
  exact he.comp (continuous_ideleClassToRayLimit K)

end NumberField
