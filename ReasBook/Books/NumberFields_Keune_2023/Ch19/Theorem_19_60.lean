/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import NumberFields_Keune_2023.Ch19.Theorem_19_60_Cofinal

/-! # Theorem 19.45 · Keune, *Number Fields* -/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory

variable {I : Type u} [Preorder I] [IsDirectedOrder I]
variable {C : Type v} [Category C]

noncomputable def colimit_subset_iso (J : Set I) (hJ : IsCofinal J) (X : I ⥤ C) [HasColimit X]
    [HasColimit ((Subtype.mono_coe J).functor ⋙ X)] :
    colimit ((Subtype.mono_coe J).functor ⋙ X) ≅ colimit X :=
  @Functor.Final.colimitIso (Subtype J) (Preorder.smallCategory (Subtype J)) I
    (Preorder.smallCategory I) (Subtype.mono_coe J).functor (Ch19.final_inclusion J hJ) C _ X _

theorem ι_colimit_subset_iso_hom (J : Set I) (hJ : IsCofinal J) (X : I ⥤ C) [HasColimit X]
    [HasColimit ((Subtype.mono_coe J).functor ⋙ X)] (j : J) :
    colimit.ι ((Subtype.mono_coe J).functor ⋙ X) j ≫ (colimit_subset_iso J hJ X).hom =
      colimit.ι X (j : I) := by
  letI := Ch19.final_inclusion J hJ
  exact Functor.Final.ι_colimitIso_hom (Subtype.mono_coe J).functor X j

theorem ι_colimit_subset_iso_inv (J : Set I) (hJ : IsCofinal J) (X : I ⥤ C) [HasColimit X]
    [HasColimit ((Subtype.mono_coe J).functor ⋙ X)] (i : I) (j : J) (hij : i ≤ (j : I)) :
    colimit.ι X i ≫ (colimit_subset_iso J hJ X).inv =
      X.map (homOfLE hij) ≫ colimit.ι ((Subtype.mono_coe J).functor ⋙ X) j := by
  apply (colimit_subset_iso J hJ X).comp_inv_eq.mpr
  calc
    colimit.ι X i = X.map (homOfLE hij) ≫ colimit.ι X (j : I) :=
      (colimit.w X (homOfLE hij)).symm
    _ = X.map (homOfLE hij) ≫
        (colimit.ι ((Subtype.mono_coe J).functor ⋙ X) j ≫ (colimit_subset_iso J hJ X).hom) :=
      congrArg (fun k ↦ X.map (homOfLE hij) ≫ k) (ι_colimit_subset_iso_hom J hJ X j).symm
    _ = _ := (Category.assoc _ _ _).symm

end CategoryTheory
