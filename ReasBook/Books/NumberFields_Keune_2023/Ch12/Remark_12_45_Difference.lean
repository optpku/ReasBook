/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_Levels

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

set_option maxHeartbeats 1200000 in
lemma difference (P : E →+ E) (hP : ∀ x, ∑ g : G, g • P (g⁻¹ • x) = x)
    (U : AddSubgroup E) (ha : ∀ x ∈ U, ∀ g : G, g • x ∈ U)
    (hp : ∀ x ∈ U, P x ∈ U)
    (σ : G) (hs : ∀ g : G,g ∈ Subgroup.zpowers σ) (x : E) (hx : x ∈ U) :
    ∃ y ∈ U, σ • y - y = x - P (∑ g : G,g • x) := by
  classical
  let δ : U →+ E :=
    { toFun := fun z => σ • z.val - z.val
      map_zero' := by simp
      map_add' := by intro a b; simp only [AddSubgroup.coe_add,smul_add]; abel }
  let H : Subgroup G :=
    { carrier := {g | ∀ a ∈ U, g • a - a ∈ δ.range}
      one_mem' := by intro a _; simp
      mul_mem' := by
        intro g h hg hh a he
        rw [mul_smul,← sub_add_sub_cancel (g • h • a) (h • a) a]
        exact δ.range.add_mem (hg _ (ha _ he h)) (hh a he)
      inv_mem' := by
        intro g hg a he
        have h := δ.range.neg_mem (hg _ (ha _ he g⁻¹))
        rwa [smul_inv_smul,neg_sub] at h }
  have hle : Subgroup.zpowers σ ≤ H :=
    Subgroup.zpowers_le.mpr (fun a ha => ⟨⟨a,ha⟩,rfl⟩)
  have hh : (∑ g : G,(g • P (g⁻¹ • x) - P (g⁻¹ • x))) ∈ δ.range :=
    δ.range.sum_mem fun g _ => hle (hs g) _ (hp _ (ha _ hx _))
  have he : ∑ g : G, g⁻¹ • x = ∑ g : G,g • x := Equiv.sum_comp (Equiv.inv G) (fun g => g • x)
  rw [Finset.sum_sub_distrib,hP,← map_sum,he] at hh
  obtain ⟨y,hy⟩ := hh
  exact ⟨y,y.property,hy⟩

set_option maxHeartbeats 1200000 in
lemma prod_linear {ι : Type*} (U V : AddSubgroup E) (hm : ∀ x ∈ U, ∀ y ∈ U, x * y ∈ V)
    (s : Finset ι) (f : ι → E) (hf : ∀ i, f i - 1 ∈ U)
    (hv : V ≤ U) :
    (∏ i ∈ s,f i) - 1 - ∑ i ∈ s,(f i - 1) ∈ V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    have h : (∏ i ∈ s,f i)-1 ∈ U := by
      simpa using U.add_mem (hv ih) (U.sum_mem (fun i _ => hf i) (t := s))
    convert V.add_mem (hm _ (hf a) _ h) ih using 1
    ring

end NFLocal
