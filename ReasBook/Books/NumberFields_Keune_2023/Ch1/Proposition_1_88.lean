/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Discriminant
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

/-! # Proposition 1.41 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Module

universe u v

variable {K : Type u} {ι : Type v}
variable [Field K] [NumberField K]
variable [Fintype ι] [DecidableEq ι]

namespace NumberField

theorem discr_eq_relIndex_sq_mul_discr (bα bβ : Basis ι ℚ K)
    (h : Submodule.span ℤ (Set.range bβ) ≤ Submodule.span ℤ (Set.range bα)) :
    Algebra.discr ℚ bβ =
      (((Submodule.span ℤ (Set.range bβ)).toAddSubgroup.relIndex
        (Submodule.span ℤ (Set.range bα)).toAddSubgroup : ℕ) : ℚ) ^ 2 * Algebra.discr ℚ bα := by
  have hidx := AddSubgroup.relIndex_eq_abs_det
    (Submodule.span ℤ (Set.range bβ)).toAddSubgroup
    (Submodule.span ℤ (Set.range bα)).toAddSubgroup h bβ bα
    (Submodule.span_int_eq_addSubgroupClosure _) (Submodule.span_int_eq_addSubgroupClosure _)
  rw [hidx, sq_abs, Basis.det_apply]
  simpa only [Basis.toMatrix_map_vecMul] using Algebra.discr_of_matrix_vecMul bα (bα.toMatrix bβ)

theorem discr_eq_relIndex_sq_mul_discr_of_lattices (Λ Γ : Submodule ℤ K) (bα bβ : Basis ι ℚ K)
    (hΛ : Λ = Submodule.span ℤ (Set.range bα)) (hΓ : Γ = Submodule.span ℤ (Set.range bβ))
    (h : Γ ≤ Λ) :
    Algebra.discr ℚ bβ = ((Γ.toAddSubgroup.relIndex Λ.toAddSubgroup : ℕ) : ℚ) ^ 2 *
      Algebra.discr ℚ bα := by
  subst Λ
  subst Γ
  exact discr_eq_relIndex_sq_mul_discr bα bβ h

end NumberField
