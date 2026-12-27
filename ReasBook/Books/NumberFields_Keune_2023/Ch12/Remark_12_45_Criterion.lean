/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_Period
public import NumberFields_Keune_2023.Ch12.Remark_12_45_Solve

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open Rep.FiniteCyclicGroup
set_option maxHeartbeats 1200000 in
lemma criterion {G : Type} [CommGroup G] [Fintype G] {X : Type u} [CommGroup X]
    [MulDistribMulAction G X] (σ : G) (H : Subgroup X) [Finite (X ⧸ H)]
    (hs : ∀ x ∈ H, ∀ g : G, g • x ∈ H)
    (he : ∀ x ∈ H, ((∏ g : G,g • x) = 1 → ∃ z ∈ H, σ • z = x*z) ∧
      (σ • x = x → ∃ z ∈ H, (∏ g : G, g • z) = x)) :
    herbrandQuotient (Rep.ofMulDistribMulAction G X) σ = 1 := by
  let A := Rep.ofMulDistribMulAction G X
  let π := (MonoidHom.toAdditive (QuotientGroup.mk' H)).toIntLinearMap
  have hπ (x : Additive X) : π x = 0 ↔ x.toMul ∈ H := QuotientGroup.eq_one_iff x.toMul
  have hp : Function.Surjective π := fun y => by
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective H y.toMul
    exact ⟨Additive.ofMul x,congrArg Additive.ofMul hx⟩
  have hn (x : Additive X) : A.norm.hom x = Additive.ofMul (∏ g : G,g • x.toMul) := by
    rw [Rep.norm_apply,Representation.norm,LinearMap.sum_apply,ofMul_prod]
    rfl
  refine period (R := ℤ) A σ (Q := Additive (X ⧸ H)) π hp ?_ ?_ ?_ ?_
  · intro x hx
    exact (hπ _).mpr (H.div_mem (hs _ ((hπ x).mp hx) σ) ((hπ x).mp hx))
  · intro x hx
    rw [hn]
    apply (hπ (Additive.ofMul (∏ g : G,g • (show Additive X from x).toMul))).mpr
    exact H.prod_mem fun g _ => hs _ ((hπ x).mp hx) g
  · intro x hx h
    rw [hn] at h
    obtain ⟨z,hz,he⟩ := (he _ ((hπ x).mp hx)).1 (congrArg Additive.toMul h)
    exact ⟨Additive.ofMul z,(hπ _).mpr hz,congrArg Additive.ofMul (div_eq_iff_eq_mul.mpr he)⟩
  · intro x hx h
    obtain ⟨z,hz,he⟩ := (he _ ((hπ x).mp hx)).2 (congrArg Additive.toMul (sub_eq_zero.mp h))
    exact ⟨Additive.ofMul z,(hπ _).mpr hz,(hn _).trans (congrArg Additive.ofMul he)⟩

end NFLocal
