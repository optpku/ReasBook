/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_105_GaussMap
public import Mathlib.Algebra.ContinuedFractions.Computation.Translations

@[expose] public section

noncomputable section

namespace Real

def cfEval : List ℤ → ℝ → ℝ
  | [], y => y
  | a :: l, y => (a : ℝ) + (cfEval l y)⁻¹

/-- Unfolding of `Real.cfEval` at the empty list: `⟨y⟩ = y`, the base case of the recursion. -/
@[simp]
theorem cfEval_nil (y : ℝ) : cfEval [] y = y := rfl

/-- Unfolding of `Real.cfEval` at a nonempty list, `⟨a, a₂, …, aₙ, y⟩ = a + 1/⟨a₂, …, aₙ, y⟩`:
the recursion step of the continued fraction value. -/
@[simp]
theorem cfEval_cons (a : ℤ) (l : List ℤ) (y : ℝ) :
    cfEval (a :: l) y = (a : ℝ) + (cfEval l y)⁻¹ := rfl

theorem cfEval_floor_eq_convs' (x : ℝ) (n : ℕ) :
    cfEval (List.ofFn fun i : Fin n => ⌊(gaussMap^[i]) x⌋) ((⌊(gaussMap^[n]) x⌋ : ℤ) : ℝ) =
      (GenContFract.of x).convs' n  := by
  induction n generalizing x with
  | zero => simp [GenContFract.zeroth_conv'_eq_h, GenContFract.of_h_eq_floor]
  | succ n ih =>
    rw [List.ofFn_succ, GenContFract.convs'_succ]
    simp only [Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ,
      Function.iterate_succ_apply, cfEval_cons, ih (gaussMap x)]
    simp only [gaussMap, one_div]

end Real
