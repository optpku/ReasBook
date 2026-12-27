/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Theorem_19_63_Cofinal
public import Mathlib.CategoryTheory.Limits.Final

@[expose] public section

open CategoryTheory Limits

namespace Ch19

universe u v

variable {I : Type u} [Preorder I] [IsDirectedOrder I]

/-- A colimit indexed by a cofinal subset `J` exists whenever the colimit of the inductive system
`X : I ⥤ C` over `I` exists, carried across the final inclusion by
`Functor.Final.comp_hasColimit`. -/
theorem hasColimit_restrict {C : Type v} [Category C] (J : Set I) (hJ : IsCofinal J) (X : I ⥤ C)
    [HasColimit X] : HasColimit ((Subtype.mono_coe J).functor ⋙ X) :=
  let _ := Ch19.final_inclusion J hJ
  Functor.Final.comp_hasColimit (C := Subtype J) (F := (Subtype.mono_coe J).functor) (G := X)

end Ch19
