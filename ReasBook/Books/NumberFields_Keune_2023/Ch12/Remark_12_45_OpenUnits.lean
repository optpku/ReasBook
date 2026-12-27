/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_Compact

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (v : Valuation E ℤᵐ⁰) [v.Compatible]

set_option maxHeartbeats 1200000 in
lemma near_unit (x : E) (h : v (x - 1) < 1) : ∃ u : 𝒪[E]ˣ, ((u : 𝒪[E]) : E) = x := by
  have he : v x = 1 := (v.map_eq_of_sub_lt (by simpa using h : v (x-1) < v 1)).trans (map_one _)
  have hx : x ≠ 0 := fun h => by simp [h] at he
  have h₁ : x ∈ (𝒪[E] : Subring E) :=
    (valuation E).vle_one_iff.mp (v.vle_one_iff.mpr he.le)
  have h₂ : x⁻¹ ∈ (𝒪[E] : Subring E) :=
    (valuation E).vle_one_iff.mp (v.vle_one_iff.mpr (by simp [he]))
  exact ⟨⟨⟨x,h₁⟩,⟨x⁻¹,h₂⟩,Subtype.ext (mul_inv_cancel₀ hx),Subtype.ext (inv_mul_cancel₀ hx)⟩,rfl⟩

set_option maxHeartbeats 1200000 in
lemma small_units (U : AddSubgroup E) (ho : IsOpen (U : Set E))
    (hi : ∀ x ∈ U, v x < 1)
    (hm : ∀ x ∈ U, ∀ y ∈ U, x * y ∈ U)
    (hb : ∀ x ∈ U, ∀ y, v y ≤ v x → x * y ∈ U) :
    ∃ H : Subgroup 𝒪[E]ˣ, Finite (𝒪[E]ˣ ⧸ H) ∧
      ∀ u : 𝒪[E]ˣ,u ∈ H ↔ ((u : 𝒪[E]) : E)-1 ∈ U := by
  letI := IsTopologicalAddGroup.rightUniformSpace E
  haveI := isUniformAddGroup_of_addCommGroup (G := E)
  haveI : T1Space E := inferInstance
  haveI : CompactSpace 𝒪[E] := inferInstance
  let f := (𝒪[E] : Subring E).subtype.toMonoidHom.comp (Units.coeHom _)
  let H : Subgroup 𝒪[E]ˣ :=
    { carrier := {x | f x - 1 ∈ U}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        change f (x*y)-1 ∈ U
        change f x-1 ∈ U at hx
        change f y-1 ∈ U at hy
        rw [map_mul]
        convert U.add_mem (U.add_mem hx hy) (hm _ hx _ hy) using 1;ring
      inv_mem' := by
        intro x hx
        change f x-1 ∈ U at hx
        change f x⁻¹-1 ∈ U
        have he := (v.map_eq_of_sub_lt (by simpa using hi _ hx : v (f x-1) < v 1)).trans (map_one _)
        have h : f x * f x⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
        have he' : v (f x⁻¹) = 1 := by
          have e := congrArg v h; simpa [he] using e
        have ht : v (f x⁻¹-1) ≤ v (f x-1) := by
          rw [← one_mul (v (f x-1)),← he',← map_mul,mul_sub,mul_comm (f x⁻¹),h,mul_one,
            v.map_sub_swap]
        convert U.neg_mem (U.add_mem hx (hb _ hx _ ht)) using 1
        linear_combination h }
  refine ⟨H,Subgroup.quotient_finite_of_isOpen H ?_,fun _ => Iff.rfl⟩
  have hf : Continuous f := continuous_subtype_val.comp Units.continuous_val
  exact ho.preimage (hf.sub continuous_const)

end NFLocal
