/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_20
public import NumberFields_Keune_2023.Ch15.Proposition_15_27

@[expose] public noncomputable section
universe u
open scoped WithZero
namespace LocalField.NFTame
set_option backward.isDefEq.respectTransparency false
variable {F E : Type u} [Field F] [Field E] [Algebra F E] {n : ℕ}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open NumberField

set_option maxHeartbeats 1600000 in
/-- A single finite abelian field suffices for all the roots in the pairing.
Apply the finite Kummer correspondence to the entire multiplicative group. -/
lemma radical_field (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (hn : 0 < n) (hζ : (primitiveRoots n F).Nonempty) :
    ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧
      IsAbelianGalois F L ∧ ∀ b : Fˣ, ∀ z : AlgebraicClosure F,
        z^n = algebraMap F (AlgebraicClosure F) (b:F) → z ∈ L := by
  let P := (powMonoidHom n : Fˣ →* Fˣ).range
  let A := (⊤ : Subgroup Fˣ)
  have hc : 0 < Nat.card (unitsModNthPowers F n) := by
    rw [card_unitsModNthPowers_eq_pow_residue_valuation F n hn.ne' hζ,
      residueValuationPower]
    exact Nat.mul_pos (pow_pos hn _) (pow_pos Nat.card_pos _)
  have hfin : Finite (A ⧸ P.subgroupOf A) := by
    refine (Nat.card_pos_iff.mp ?_).2
    change 0 < P.relIndex ⊤
    rw [Subgroup.relIndex_top_right]
    exact hc
  obtain ⟨e,_,he⟩ := exists_kummerCorrespondence hn.ne' hζ
  let U := e.symm ⟨A, le_top, hfin⟩
  refine ⟨U.val, U.property.1, U.property.2.1, fun b z hz => ?_⟩
  unfold U
  rw [he]
  exact IntermediateField.subset_adjoin F _ ⟨⟨b, Subgroup.mem_top _⟩, hz⟩

end LocalField.NFTame
