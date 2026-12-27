/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Proposition_20_19
public import NumberFields_Keune_2023.Ch20.Notation_20_27_IdeleNorm
public import NumberFields_Keune_2023.Ch20.Notation_20_27_IdeleClassGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

open scoped NumberField

noncomputable section

universe u

namespace NumberField

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [NumberField K]

def ideleNormKernel : Subgroup (IdeleGroup K) :=
  (ideleNorm K).ker

/-- Membership in the content kernel `J₀(K)`: an idèle lies in `J₀(K)` exactly when its
content is `1`, i.e. `ideleNorm K α = 1`. -/
lemma mem_ideleNormKernel_iff {α : IdeleGroup K} :
    α ∈ ideleNormKernel K ↔ ideleNorm K α = 1 :=
  Iff.rfl

def ideleClassGroupNorm : IdeleClassGroup K →* {x : ℝ // 0 < x} :=
  QuotientGroup.lift (principalIdeleSubgroup K) (ideleNorm K) (by
    rintro _ ⟨x,rfl⟩
    exact ideleNorm_principalIdele K x)

/-- The induced map `C(K) →* ℝ_{>0}` is the content on representatives: it sends the class
`IdeleClassGroup.mk K α` of an idèle `α` to `ideleNorm K α`. -/
lemma ideleClassGroupNorm_mk (α : IdeleGroup K) :
    ideleClassGroupNorm K (IdeleClassGroup.mk K α) = ideleNorm K α :=
  rfl

/-- The induced map `C(K) →* ℝ_{>0}` is surjective. -/
theorem ideleClassGroupNorm_surjective : Function.Surjective (ideleClassGroupNorm K) :=
  by
    intro t
    obtain ⟨a,ha⟩ := ideleNorm_surjective K t
    exact ⟨IdeleClassGroup.mk K a,(ideleClassGroupNorm_mk K a).trans ha⟩

/-- The induced map `C(K) →* ℝ_{>0}` is continuous, for the quotient topology on the
idèle class group `C(K)`. -/
theorem ideleClassGroupNorm_continuous : Continuous (ideleClassGroupNorm K) :=
  (QuotientGroup.isQuotientMap_mk (principalIdeleSubgroup K)).continuous_iff.mpr
    (ideleNorm_continuous K)

def ideleClassGroupNormKernel : Subgroup (IdeleClassGroup K) :=
  (ideleClassGroupNorm K).ker

/-- Membership in the kernel `C₀(K)` of the induced map: an idèle class lies in `C₀(K)` exactly
when its content is `1`, i.e. `ideleClassGroupNorm K x = 1`. -/
lemma mem_ideleClassGroupNormKernel_iff {x : IdeleClassGroup K} :
    x ∈ ideleClassGroupNormKernel K ↔ ideleClassGroupNorm K x = 1 :=
  Iff.rfl

theorem principalIdeleSubgroup_le_ideleNormKernel :
    principalIdeleSubgroup K ≤ ideleNormKernel K :=
  by
    rintro _ ⟨x,rfl⟩
    exact ideleNorm_principalIdele K x

set_option maxHeartbeats 630000 in
theorem isClosed_principalIdeleSubgroup_subgroupOf :
    IsClosed (((principalIdeleSubgroup K).subgroupOf (ideleNormKernel K) :
      Subgroup (ideleNormKernel K)) : Set (ideleNormKernel K)) :=
  by
    letI : T2Space (AdeleRing (𝓞 K) K) := by
      unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
      infer_instance
    letI := principalIdeleSubgroup_discrete K
    have hc : IsClosed (principalIdeleSubgroup K : Set (IdeleGroup K)) :=
      Subgroup.isClosed_of_discrete
    exact hc.preimage continuous_subtype_val

theorem ideleClassGroupNormKernel_eq_map :
    ideleClassGroupNormKernel K = (ideleNormKernel K).map (IdeleClassGroup.mk K) :=
  by
    ext x
    obtain ⟨a,rfl⟩ := IdeleClassGroup.mk_surjective K x
    constructor
    · exact fun h => ⟨a,h,rfl⟩
    · rintro ⟨b,hb,he⟩
      rw [← he]
      exact hb

/-- The restriction of the projection `J(K) →* C(K)` to the content kernel `J₀(K)`, viewed as a
homomorphism `J₀(K) →* C₀(K)`; its kernel is `Kˣ ≤ J₀(K)` and it is surjective by
`ideleClassGroupNormKernel_eq_map`. -/
def ideleNormKernelToClassGroupKernel :
    ideleNormKernel K →* ideleClassGroupNormKernel K where
  toFun α := ⟨IdeleClassGroup.mk K α, by
    rw [mem_ideleClassGroupNormKernel_iff, ideleClassGroupNorm_mk]
    exact (mem_ideleNormKernel_iff K).mp α.2⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' _ _ := by
    apply Subtype.ext
    simp

/-- The homomorphism `J₀(K) →* C₀(K)` induced by the projection is surjective, because
`C₀(K)` is the image of `J₀(K)` in `C(K)`. -/
lemma ideleNormKernelToClassGroupKernel_surjective :
    Function.Surjective (ideleNormKernelToClassGroupKernel K) :=
  by
    rintro ⟨x,hx⟩
    rw [ideleClassGroupNormKernel_eq_map] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    exact ⟨⟨a,ha⟩,rfl⟩

/-- The kernel of the homomorphism `J₀(K) →* C₀(K)` induced by the projection is the
subgroup of principal idèles `Kˣ ≤ J₀(K)`. -/
lemma ideleNormKernelToClassGroupKernel_ker :
    (ideleNormKernelToClassGroupKernel K).ker =
      (principalIdeleSubgroup K).subgroupOf (ideleNormKernel K) :=
  by
    ext a
    rw [MonoidHom.mem_ker,Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff (N:=principalIdeleSubgroup K) (a:IdeleGroup K)

set_option maxHeartbeats 630000 in
noncomputable def ideleNormKernelQuotientEquiv :
    (ideleNormKernel K ⧸ (principalIdeleSubgroup K).subgroupOf (ideleNormKernel K)) ≃*
      ideleClassGroupNormKernel K :=
  MulEquiv.trans
    (QuotientGroup.quotientMulEquivOfEq
      (ideleNormKernelToClassGroupKernel_ker K).symm)
    (QuotientGroup.quotientKerEquivOfRightInverse
      (ideleNormKernelToClassGroupKernel K)
      (fun x ↦ (ideleNormKernelToClassGroupKernel_surjective K).hasRightInverse.choose x)
      (ideleNormKernelToClassGroupKernel_surjective K).hasRightInverse.choose_spec)

/-- It is the induced map on the quotient by principal idèles that is injective. -/
lemma ideleNormKernelQuotientEquiv_injective :
    Function.Injective (ideleNormKernelQuotientEquiv K) :=
  (ideleNormKernelQuotientEquiv K).injective

end NumberField
