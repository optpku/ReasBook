/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Extension
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Proposition 19.69 · Keune, *Number Fields* -/

@[expose] public section

open IntermediateField

variable {K L Kbar : Type u} [Field K] [Field L] [Field Kbar]
  [Algebra K L] [Algebra K Kbar] [Algebra.IsAlgebraic K L]

theorem IntermediateField.exists_algHom_of_isAlgClosure
    [IsAlgClosure K Kbar] (M : IntermediateField K L) (σ : M →ₐ[K] Kbar) :
    ∃ τ : L →ₐ[K] Kbar, τ.restrictDomain M = σ := by
  letI : IsAlgClosed Kbar := IsAlgClosure.isAlgClosed K
  apply IntermediateField.exists_algHom_of_splits' σ
  intro x
  exact ⟨(Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral.tower_top, IsAlgClosed.splits _⟩
