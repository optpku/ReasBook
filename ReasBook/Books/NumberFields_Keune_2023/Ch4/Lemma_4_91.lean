/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Lemma_4_91_ContinuedFraction
public import Mathlib.NumberTheory.Real.Irrational

/-! # Lemma 4.51 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace Real

theorem cfEval_gaussMap_iterate (x : ℝ) (hx : Irrational x) (n : ℕ) :
    x = cfEval (List.ofFn fun i : Fin n ↦ ⌊(gaussMap^[i]) x⌋) (gaussMap^[n] x) := by
  suffices ∀ y : ℝ, y = cfEval (List.ofFn fun i : Fin n ↦ ⌊(gaussMap^[i]) y⌋) ((gaussMap^[n]) y) from this x
  induction n with
  | zero => intro y; rfl
  | succ n ih =>
    intro y
    rw [List.ofFn_succ]
    simp only [Fin.val_zero,Function.iterate_zero_apply,Fin.val_succ,Function.iterate_succ_apply,cfEval]
    rw [←ih (gaussMap y)]
    change y = ⌊y⌋ + ((y-⌊y⌋)⁻¹)⁻¹
    rw [inv_inv]; ring

end Real
