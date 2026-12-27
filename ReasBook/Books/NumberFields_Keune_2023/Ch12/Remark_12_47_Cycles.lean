/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_46
public import NumberFields_Keune_2023.Ch12.Remark_12_45

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

open LocalField LinearMap Rep.FiniteCyclicGroup
attribute [local instance] Units.mulDistribMulActionRight
variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

set_option maxHeartbeats 1200000 in
lemma units_one (F : Type v) [Field F] [Algebra F E] [IsGaloisGroup G F E]
    (hO : ∀ g : G,g • (𝒪[E] : Subring E) = 𝒪[E])
    (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ) (v : Valuation E ℤᵐ⁰)
    [v.Compatible] (hv : Function.Surjective v) :
    Nat.card (subCompNormHomUniform (integerUnitsRep hO) σ).homology =
      ((inc F).range.map (degreeVal v)).index := by
  letI := integerUnitsMulDistribMulAction hO
  let A := integerUnitsRep hO
  let S := subCompNormHomUniform A σ
  let k := ker S.g.hom
  let r := range S.moduleCatToCycles
  have he : Nat.card S.homology = Nat.card (↥k ⧸ r) :=
    Nat.card_congr S.moduleCatHomologyIso.toLinearEquiv.toEquiv
  let j : Multiplicative (↥k) →* Eˣ :=
    { toFun := fun w => unitInc (Additive.toMul w.toAdd.val)
      map_one' := map_one unitInc
      map_mul' := fun _ _ => map_mul unitInc _ _ }
  have hj : Function.Injective j := fun _ _ h => congrArg Multiplicative.ofAdd
    (Subtype.ext (congrArg Additive.ofMul (unitInj h)))
  have hn (x : Additive 𝒪[E]ˣ) :
      S.g.hom x = 0 ↔ prodNorm G (unitInc x.toMul) = 1 := by
    change A.norm.hom x = 0 ↔ _
    have h : A.norm.hom x = Additive.ofMul (∏ g : G,g • x.toMul) := by
      rw [Rep.norm_apply,Representation.norm,LinearMap.sum_apply,ofMul_prod];rfl
    have e : prodNorm G (unitInc x.toMul) = unitInc (∏ g : G,g • x.toMul) := by rw [map_prod];rfl
    rw [h,e,← map_one (unitInc (E := E)),unitInj.eq_iff]
    exact Additive.ofMul.injective.eq_iff
  have hjr : j.range = (delta σ).range := by
    apply le_antisymm
    · rw [hilbert F σ hσ]
      rintro _ ⟨w,rfl⟩
      exact (hn _).mp w.toAdd.property
    · rintro _ ⟨z,rfl⟩
      have ht : delta σ z ∈ unitInc.range := by
        rw [unitRange v]
        change degreeVal v ((σ • z)/z) = 1
        rw [map_div,div_eq_one]
        change Multiplicative.ofAdd (WithZero.log (v (σ • (z:E)))) = _
        rw [invariant hO v];rfl
      obtain ⟨a,ha⟩ := ht
      have ha' : prodNorm G (unitInc a) = 1 := by
        rw [ha]
        exact (hilbert F σ hσ).le (show delta σ z ∈ (delta σ).range from ⟨z,rfl⟩)
      exact ⟨Multiplicative.ofAdd (⟨Additive.ofMul a,(hn _).mpr ha'⟩ : k),ha⟩
  let R := r.toAddSubgroup.toSubgroup
  have hr : R.map j = unitInc.range.map (delta σ) := by
    apply le_antisymm
    · rintro _ ⟨w,hw,rfl⟩
      obtain ⟨a,ha⟩ := (show w.toAdd ∈ r from hw)
      change Additive 𝒪[E]ˣ at a
      change unitInc (Additive.toMul w.toAdd.val) ∈ _
      rw [← ha]
      refine ⟨unitInc (Additive.toMul a),⟨_,rfl⟩,?_⟩
      change _ = unitInc ((σ • Additive.toMul a) / Additive.toMul a)
      rw [map_div];rfl
    · rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
      refine ⟨Multiplicative.ofAdd (S.moduleCatToCycles (Additive.ofMul a)),⟨_,rfl⟩,?_⟩
      change unitInc ((σ • a)/a) = _
      rw [map_div];rfl
  rw [he]
  change R.index = _
  have h := Subgroup.index_comap (R.map j) j
  rw [Subgroup.comap_map_eq_self_of_injective hj,hjr,hr,← Subgroup.index_comap,
    Subgroup.comap_map_eq,unitRange v,← NFLocal.fixed F σ hσ,sup_comm] at h
  rw [h,Subgroup.index_map,MonoidHom.range_eq_top.mpr (degree_surj v hv),Subgroup.index_top,mul_one]

end NFLocal
