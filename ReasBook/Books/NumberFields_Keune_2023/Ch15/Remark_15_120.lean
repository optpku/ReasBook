/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_129_Transversal
public import NumberFields_Keune_2023.Ch15.Exercise_15_98_Transfer
public import NumberFields_Keune_2023.Ch15.Proposition_15_118
public import NumberFields_Keune_2023.Ch15.Remark_15_119

@[expose] public section

noncomputable section

universe u

namespace Subgroup

variable {G : Type u} [Group G]

theorem transfer_commutator_eq_one [Finite G] :
    Subgroup.transfer (_root_.commutator G) = 1 := by
  apply MonoidHom.ext
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (_root_.commutator G) x
  exact NFTransfer.transfer_one (Abelianization.of : _root_.commutator G →* _) g

theorem transfer_commutator_apply_eq_one [Finite G] (x : Abelianization G) :
    Subgroup.transfer (_root_.commutator G) x = 1 := by
  rw [transfer_commutator_eq_one]
  rfl

end Subgroup

namespace NumberField

variable {K K₁ K₂ : Type u} [Field K] [NumberField K] [Field K₁] [NumberField K₁] [Field K₂]
  [NumberField K₂] [Algebra K K₁] [Algebra K₁ K₂] [Algebra K K₂] [IsScalarTower K K₁ K₂]
  [FiniteDimensional K K₂] [IsGalois K K₂]

end NumberField
