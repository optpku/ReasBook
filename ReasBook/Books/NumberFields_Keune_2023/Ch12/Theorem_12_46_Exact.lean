/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_46_Valuation
public import NumberFields_Keune_2023.Ch12.Theorem_12_46_Hilbert
public import NumberFields_Keune_2023.Ch12.Theorem_12_46_Comparison

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

open LocalField
attribute [local instance] Units.mulDistribMulActionRight
variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

set_option maxHeartbeats 1200000 in
lemma good_subgroup (F : Type v) [Field F] [Algebra F E] [IsGaloisGroup G F E]
    (hO : ∀ g : G,g • (𝒪[E] : Subring E) = 𝒪[E])
    (σ : G) (hσ : ∀ g : G,g ∈ Subgroup.zpowers σ) :
    ∃ H : Subgroup Eˣ, H ≤ unitInc.range ∧ H.relIndex unitInc.range ≠ 0 ∧
      H.map (delta σ) ≤ H ∧ H.map (prodNorm G) ≤ H ∧
      H ⊓ (delta σ).ker ≤ H.map (prodNorm G) ∧ H ⊓ (prodNorm G).ker ≤ H.map (delta σ) := by
  letI := integerUnitsMulDistribMulAction hO
  obtain ⟨H,hf,hs,he⟩ := exists_small F hO σ hσ
  letI := hf
  have hd (x : 𝒪[E]ˣ) : delta σ (unitInc x) = unitInc ((σ • x)/x) := by rw [map_div];rfl
  have hn (x : 𝒪[E]ˣ) : prodNorm G (unitInc x) = unitInc (∏ g : G,g • x) := by rw [map_prod];rfl
  refine ⟨H.map unitInc,H.map_le_range _,?_,?_,?_,?_,?_⟩
  · rw [← Subgroup.index_comap,Subgroup.comap_map_eq_self_of_injective unitInj]
    exact Nat.card_pos.ne'
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,H.div_mem (hs _ hx σ) hx,(hd x).symm⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,H.prod_mem (fun g _ => hs _ hx g),(hn x).symm⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,hh⟩
    change delta σ (unitInc x) = 1 at hh
    rw [hd,← map_one (unitInc (E := E))] at hh
    obtain ⟨z,hz,h⟩ := (he x hx).2 (div_eq_one.mp (unitInj hh))
    exact ⟨unitInc z,⟨z,hz,rfl⟩,by rw [hn,h]⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,hh⟩
    change prodNorm G (unitInc x) = 1 at hh
    rw [hn,← map_one (unitInc (E := E))] at hh
    obtain ⟨z,hz,h⟩ := (he x hx).1 (unitInj hh)
    exact ⟨unitInc z,⟨z,hz,rfl⟩,by rw [hd,div_eq_iff_eq_mul.mpr h]⟩

end NFLocal
