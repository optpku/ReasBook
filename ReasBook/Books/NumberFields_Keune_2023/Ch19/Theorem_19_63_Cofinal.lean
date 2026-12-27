/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Order.Cofinal
public import Mathlib.Order.Directed
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Filtered.Final

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Ch19

universe u v

variable {I : Type u} [Preorder I]

theorem isDirectedOrder_subtype [IsDirectedOrder I] (J : Set I) (hJ : IsCofinal J) :
    IsDirectedOrder J := by
  rw [← directedOn_iff_isDirectedOrder]
  exact DirectedOn.of_isCofinalFor directedOn_univ (Set.subset_univ _)
    (fun _ _ => by obtain ⟨j, hj, hij⟩ := hJ _; exact ⟨j, hj, hij⟩)

theorem final_inclusion [IsDirectedOrder I] (J : Set I) (hJ : IsCofinal J) :
    (Subtype.mono_coe J).functor.Final := by
  have : IsDirectedOrder (Subtype J) := isDirectedOrder_subtype J hJ
  rw [Monotone.final_functor_iff]
  intro i
  obtain ⟨j, hj, hij⟩ := hJ i
  exact ⟨⟨j, hj⟩, hij⟩

theorem initial_op_inclusion [IsDirectedOrder I] (J : Set I) (hJ : IsCofinal J) :
    ((Subtype.mono_coe J).functor.op).Initial :=
  @Functor.initial_op_of_final _ _ _ _ (Subtype.mono_coe J).functor (final_inclusion J hJ)

noncomputable def restrict {C : Type v} [Category C] (J : Set I) (X : Iᵒᵖ ⥤ C) :
    (Subtype J)ᵒᵖ ⥤ C :=
  (Subtype.mono_coe J).functor.op ⋙ X

theorem hasLimit_restrict {C : Type v} [Category C] [IsDirectedOrder I] (J : Set I)
    (hJ : IsCofinal J) (X : Iᵒᵖ ⥤ C) [HasLimit X] : HasLimit (restrict J X) :=
  @Functor.Initial.comp_hasLimit ((Subtype J)ᵒᵖ) _ Iᵒᵖ _ (Subtype.mono_coe J).functor.op
    (initial_op_inclusion J hJ) C _ X _

noncomputable def limitIso {C : Type v} [Category C] [IsDirectedOrder I] (J : Set I)
    (hJ : IsCofinal J) (X : Iᵒᵖ ⥤ C) [HasLimit X] [HasLimit (restrict J X)] :
    limit (restrict J X) ≅ limit X :=
  @Functor.Initial.limitIso ((Subtype J)ᵒᵖ) _ Iᵒᵖ _ (Subtype.mono_coe J).functor.op
    (initial_op_inclusion J hJ) C _ X _

end Ch19
