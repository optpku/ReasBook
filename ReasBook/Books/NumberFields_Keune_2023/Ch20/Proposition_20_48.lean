/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import NumberFields_Keune_2023.Ch20.Notation_20_46
public import NumberFields_Keune_2023.Ch20.Theorem_20_30

@[expose] public section

namespace NumberField

universe u
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1000000 in
/-- The ray class of a representative can be kept fixed while normalizing its content. -/
lemma ray_surjective_norm_one {K : Type u} [Field K] [NumberField K] (m : Modulus K) :
    Function.Surjective (m.ideleClassToRay.comp (ideleClassGroupNormKernel K).subtype) := by
  letI : Finite m.RayClassGroup := Modulus.NFRay.finite_ray m
  let d := Nat.card m.RayClassGroup
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  intro v
  obtain ⟨a,ha⟩ := m.ideleClassToRay_surjective v
  let t := ideleClassGroupNorm K a
  let u : {x : ℝ // 0 < x} := ⟨t.val ^ (d:ℝ)⁻¹,Real.rpow_pos_of_pos t.2 _⟩
  have hu : u^d = t := by
    apply Subtype.ext
    change (t.val ^ (d:ℝ)⁻¹)^d = t.val
    rw [← Real.rpow_mul_natCast t.2.le,inv_mul_cancel₀ hd,Real.rpow_one]
  obtain ⟨b,hb⟩ := ideleClassGroupNorm_surjective K u
  have he : a / b^d ∈ ideleClassGroupNormKernel K := by
    rw [mem_ideleClassGroupNormKernel_iff,map_div,map_pow,hb,hu]
    exact div_self' t
  refine ⟨⟨_,he⟩,?_⟩
  change m.ideleClassToRay (a / b^d) = v
  rw [map_div,map_pow,ha,show m.ideleClassToRay b ^ d = 1 from pow_card_eq_one',div_one]
set_option maxHeartbeats 1000000 in
/-- The norm-one idèle classes already map onto the ray class limit. -/
theorem ideleClassToRayLimit_surjective_on_normKernel (K : Type u)
    [Field K] [NumberField K] :
    Function.Surjective ((ideleClassToRayLimit K).comp (ideleClassGroupNormKernel K).subtype) := by
  classical
  letI := compactSpace_ideleClassGroupNormKernel K
  intro y
  let B (m : Modulus K) := {x : ideleClassGroupNormKernel K | m.ideleClassToRay x.val = y.val m}
  have hc (m : Modulus K) : IsClosed (B m) := by
    letI : TopologicalSpace m.RayClassGroup := ⊥
    letI : DiscreteTopology m.RayClassGroup := ⟨rfl⟩
    exact isClosed_eq (m.continuous_ideleClassToRay.comp continuous_subtype_val) continuous_const
  have hn (m : Modulus K) : (B m).Nonempty := ray_surjective_norm_one m (y.val m)
  have hl {m n : Modulus K} (h : m ≤ n) : B n ⊆ B m := by
    intro a ha
    change n.ideleClassToRay a.val = y.val n at ha
    change m.ideleClassToRay a.val = y.val m
    rw [← Modulus.ideleClassToRay_transition h,ha]
    exact y.property h
  have hd : Directed (· ⊇ ·) B := fun m n => ⟨m ⊔ n,hl le_sup_left,hl le_sup_right⟩
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    B hd hn (fun m => (hc m).isCompact) hc
  exact ⟨a,Subtype.ext (funext fun m => Set.mem_iInter.mp ha m)⟩

/-- Consequently the global reciprocity map is surjective. -/
theorem ideleGlobalReciprocity_surjective {K : Type u} [Field K] [NumberField K]
    (e : GlobalArtinIsomorphism K) :
    Function.Surjective (ideleGlobalReciprocity e) := by
  intro y
  obtain ⟨a,ha⟩ := ideleClassToRayLimit_surjective_on_normKernel K (e.toMulEquiv.symm y)
  refine ⟨a.val,?_⟩
  change e.toMulEquiv (ideleClassToRayLimit K a.val) = y
  change ideleClassToRayLimit K a.val = _ at ha
  rw [ha,MulEquiv.apply_symm_apply]

end NumberField
