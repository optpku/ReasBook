/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Logic.Function.Iterate
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

noncomputable section

namespace Real

def gaussMap (x : ℝ) : ℝ := (Int.fract x)⁻¹

/-- Unfolding of `Real.gaussMap`: the Gauss map is the inverse of the fractional part,
`gaussMap x = (Int.fract x)⁻¹`. -/
theorem gaussMap_def (x : ℝ) : gaussMap x = (Int.fract x)⁻¹ := rfl

theorem gaussMap_eq_inv_sub_floor (x : ℝ) : gaussMap x = (x - ⌊x⌋)⁻¹ := rfl

/-- Termination criterion for the continued fraction expansion: the Gauss map of `x` vanishes
exactly at the integers, `gaussMap x = 0 ↔ x = ⌊x⌋`. -/
theorem gaussMap_eq_zero_iff (x : ℝ) : gaussMap x = 0 ↔ x = ⌊x⌋ := by change (x - ⌊x⌋)⁻¹ = 0 ↔ _; rw [inv_eq_zero,sub_eq_zero]

end Real

namespace Irrational

theorem gaussMap {x : ℝ} (h : Irrational x) : Irrational (Real.gaussMap x) := by change Irrational (x - ⌊x⌋)⁻¹; rwa [irrational_inv_iff,irrational_sub_intCast_iff]

/-- Iterating the Gauss map keeps an irrational number irrational, so the orbit occurring in the
definition of tail equivalence stays inside `ℝ \ ℚ`. -/
theorem gaussMap_iterate {x : ℝ} (h : Irrational x) (k : ℕ) :
    Irrational ((Real.gaussMap^[k]) x) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.gaussMap

end Irrational
