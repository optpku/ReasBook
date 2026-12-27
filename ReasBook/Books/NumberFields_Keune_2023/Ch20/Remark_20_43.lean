/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Theorem_20_42_IdealMap
public import NumberFields_Keune_2023.Ch20.Lemma_20_40

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

/-- To pass from an idèle class modulo m to its ray class, choose an
idèle congruent to one modulo m and take its associated fractional ideal. -/
theorem existsUnique_ideleModulus_mulEquiv_rayClassGroup (m : Modulus K) :
    ∃! e : m.IdeleClassGroup ≃* m.RayClassGroup,
      ∀ a : m.oneModIdeleSubgroup,
        e (Modulus.IdeleClassGroup.mk m a.val) =
          Modulus.RayClassGroup.mk m
            ⟨ideleToIdeal K a.val, Modulus.ideleToIdeal_mem_coprimeSubgroup m a⟩ := by
  let N := principalIdeleSubgroup K ⊔ m.rayIdeleSubgroup
  let f : m.oneModIdeleSubgroup →* m.IdeleClassGroup :=
    (Modulus.IdeleClassGroup.mk m).comp m.oneModIdeleSubgroup.subtype
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N y
    have hs : m.oneModIdeleSubgroup ⊔ N = ⊤ := by
      unfold N
      rw [← sup_assoc,m.oneModIdeleSubgroup_sup_principalIdeleSubgroup,top_sup_eq]
    have hx : x ∈ m.oneModIdeleSubgroup ⊔ N := by rw [hs]; exact Subgroup.mem_top x
    obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup.mp hx
    refine ⟨⟨a,ha⟩,?_⟩
    change QuotientGroup.mk' N a = QuotientGroup.mk' N (a*b)
    rw [map_mul,show QuotientGroup.mk' N b = 1 from (QuotientGroup.eq_one_iff _).mpr hb,mul_one]
  have hk : f.ker = m.rayUnitSubgroup := by
    rw [Modulus.rayUnitSubgroup_eq_subgroupOf_sup_principalIdeleSubgroup,
      sup_comm m.rayIdeleSubgroup (principalIdeleSubgroup K)]
    ext x
    exact QuotientGroup.eq_one_iff _
  let j := (QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)
  let e := MulEquiv.ofBijective m.rayClassGroupMap
    ⟨m.rayClassGroupMap_injective,m.rayClassGroupMap_surjective⟩
  have he (a : m.oneModIdeleSubgroup) : j (QuotientGroup.mk a) = f a := by
    dsimp only [j,MulEquiv.trans_apply]
    rw [QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  refine ⟨j.symm.trans e,?_,?_⟩
  · intro a
    change e (j.symm (f a)) = _
    rw [← he,j.symm_apply_apply]
    exact m.rayClassGroupMap_mk a
  · intro g hg
    ext y
    obtain ⟨a,rfl⟩ := hf y
    change g (Modulus.IdeleClassGroup.mk m a.val) = e (j.symm (f a))
    rw [← he,j.symm_apply_apply,hg]
    exact (m.rayClassGroupMap_mk a).symm

end NumberField
