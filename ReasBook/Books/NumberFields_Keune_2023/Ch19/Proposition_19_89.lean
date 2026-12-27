/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Proposition_19_89_GaloisLimit
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-! # Proposition 19.67 · Keune, *Number Fields* -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace FiniteGaloisIntermediateFields

variable (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K]

theorem iSup_eq_top [IsGalois k K] :
    (⨆ M : FiniteGaloisIntermediateField k K, (M : IntermediateField k K)) = ⊤ :=
  FiniteGaloisIntermediateFields.galoisIntermediateField_iSup_eq_top k K

theorem galoisLimitCoconeK_isColimit [IsGalois k K] :
    Nonempty (IsColimit (galoisLimitCoconeK k K)) := by
  refine ⟨Types.FilteredColimit.isColimitOf (galoisLimitSystem k K) _ ?_ ?_⟩
  · intro x
    obtain ⟨M, hx⟩ := exists_mem k K x
    exact ⟨M, ⟨x, hx⟩, rfl⟩
  · intro M N x y h
    refine ⟨M ⊔ N, homOfLE le_sup_left, homOfLE le_sup_right, Subtype.ext ?_⟩
    exact h

theorem galoisLimitCoconeK_desc [IsGalois k K]
    (s : Cocone (galoisLimitSystem k K)) :
    ∃ d : K ⟶ s.pt, ∀ M, (galoisLimitCoconeK k K).ι.app M ≫ d = s.ι.app M := by
  obtain ⟨h⟩ := galoisLimitCoconeK_isColimit k K
  exact ⟨h.desc s, h.fac s⟩

theorem galoisLimitColimitCollapse_spec [IsGalois k K]
    (M : FiniteGaloisIntermediateField k K) (x : galoisLimitSystemObj k K M) :
    galoisLimitCollapse k K (galoisLimitColimitIncl k K M x) = (Subtype.val x : K) :=
  FiniteGaloisIntermediateFields.galoisLimitCollapse_spec k K M x

theorem exists_mem_finiteGaloisIntermediateField [IsGalois k K] (x : K) :
    ∃ M : FiniteGaloisIntermediateField k K, x ∈ (M : IntermediateField k K) :=
  FiniteGaloisIntermediateFields.exists_mem k K x

end FiniteGaloisIntermediateFields
