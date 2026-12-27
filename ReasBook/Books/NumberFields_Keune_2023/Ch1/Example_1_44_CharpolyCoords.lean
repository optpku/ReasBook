/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch1.Definition_1_40
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

noncomputable section

universe u v

open Polynomial

namespace Algebra

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

theorem charpoly_natDegree (α : L) :
    (Algebra.charpoly K α).natDegree = Module.finrank K L :=
  LinearMap.charpoly_natDegree _

theorem charpoly_coeff_finrank_sub_one_eq_neg_trace (h : 0 < Module.finrank K L) (α : L) :
    (Algebra.charpoly K α).coeff (Module.finrank K L - 1) = -Algebra.trace K L α :=
  by
    let b := Module.finBasis K L
    letI : Nonempty (Fin (Module.finrank K L)) := ⟨⟨0,h⟩⟩
    rw [Algebra.charpoly_apply, ← LinearMap.charpoly_toMatrix _ b, Algebra.trace_eq_matrix_trace b]
    change (Algebra.leftMulMatrix b α).charpoly.coeff _ = _
    rw [Matrix.trace_eq_neg_charpoly_coeff, neg_neg,Fintype.card_fin]

theorem charpoly_coeff_zero_eq_norm (α : L) :
    (Algebra.charpoly K α).coeff 0 = (-1 : K) ^ Module.finrank K L * Algebra.norm K α :=
  by
    let b := Module.finBasis K L
    rw [Algebra.charpoly_apply, ← LinearMap.charpoly_toMatrix _ b, Algebra.norm_eq_matrix_det b]
    change (Algebra.leftMulMatrix b α).charpoly.coeff 0 = _
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, ← mul_assoc, ← mul_pow]
    simp

/-- The general expansion is monic: the leading coefficient of `Δ_α^{L:K}(X)` is `1`. -/
theorem charpoly_monic (α : L) : (Algebra.charpoly K α).Monic :=
  LinearMap.charpoly_monic _

/-- In a quadratic extension, the characteristic polynomial is completely determined by the trace
and the norm: `Δ_α^{L:K}(X) = X ^ 2 - C (Tr_K^L α) * X + C (N_K^L α)`. -/
theorem charpoly_eq_of_finrank_eq_two (h : Module.finrank K L = 2) (α : L) :
    Algebra.charpoly K α =
      X ^ 2 - C (Algebra.trace K L α) * X + C (Algebra.norm K α) :=
  by
    let b := Module.finBasis K L
    rw [Algebra.charpoly_apply, ← LinearMap.charpoly_toMatrix _ b, Algebra.trace_eq_matrix_trace b,
      Algebra.norm_eq_matrix_det b]
    exact Matrix.charpoly_of_card_eq_two _ (by simpa)

end Algebra
