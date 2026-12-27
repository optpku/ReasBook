/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Theorem_19_68_ColimitExactness

/-! # Theorem 19.50 · Keune, *Number Fields* -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace TopGrp

noncomputable section

variable {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

theorem colimitComponentExact (s : TopGrpSystemComp ι)
    (h : s.continuousComponentExact) : s.colimitComponentExact := by
  intro z
  induction z using Quot.inductionOn with
  | _ t =>
    rcases t with ⟨i, x⟩
    change s.limitMap' (limitLeg s.F i x) = 1 ↔
      ∃ y, s.limitMap y = limitLeg s.F i x
    rw [s.limitMap'_apply, GrpCat.FilteredColimits.colimit_one_eq s.F'' i]
    constructor
    · intro he
      change (s.F'' ⋙ forget GrpCat).ιColimitType i _ =
        (s.F'' ⋙ forget GrpCat).ιColimitType i (1 : s.F''.obj i) at he
      rw [Functor.ιColimitType_eq_iff, ← Types.FilteredColimit.rel_eq_eqvGen_colimitTypeRel] at he
      obtain ⟨j, f, g, he⟩ := he
      change (s.F''.map f).hom ((s.β.app i).hom x) = (s.F''.map g).hom 1 at he
      rw [map_one] at he
      have hn := ConcreteCategory.congr_hom (s.β.naturality f) x
      have h0 : (s.β.app j).hom ((s.F.map f).hom x) = 1 := hn.trans he
      obtain ⟨y, hy⟩ := (h j _).1 h0
      refine ⟨limitLeg s.F' j y, ?_⟩
      rw [s.limitMap_apply, hy]
      apply GrpCat.FilteredColimits.G.mk_eq
      exact ⟨j, 𝟙 j, f, by simp⟩
    · rintro ⟨y, hy⟩
      have zero (y : s.limitCarrier') :
          s.limitMap' (s.limitMap y) = 1 := by
        induction y using Quot.inductionOn with
        | _ t =>
          rcases t with ⟨j, y⟩
          change s.limitMap' (s.limitMap (limitLeg s.F' j y)) = 1
          rw [s.limitMap_apply, s.limitMap'_apply, (h j _).2 ⟨y,rfl⟩]
          exact (GrpCat.FilteredColimits.colimit_one_eq s.F'' j).symm
      rw [← s.limitMap'_apply, ← hy]
      exact (zero y).trans (GrpCat.FilteredColimits.colimit_one_eq s.F'' i)

end

end TopGrp
