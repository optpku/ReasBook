/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

noncomputable section
namespace BFGS.Sextic

def minus (t : ℝ) := (1 - Real.sqrt (1 - 2 * t / 3)) / 2
def plus (t : ℝ) := (1 + Real.sqrt (1 - 2 * t / 3)) / 2

/-- The limiting roots and bounds of Lemma 8, at zero first gradient coordinate. -/
theorem roots {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (9 / 8)) :
    6 * minus t * (1 - minus t) = t ∧ 6 * plus t * (1 - plus t) = t ∧
    t / 8 ≤ minus t ∧ minus t ≤ t / 2 ∧ 2 / 3 ≤ plus t ∧ plus t ≤ 9 / 8 := by
  obtain ⟨h0, h1⟩ := ht
  have hs := Real.sq_sqrt (show 0 ≤ 1 - 2 * t / 3 by linarith)
  have hp := Real.sqrt_nonneg (1 - 2 * t / 3)
  have hu : Real.sqrt (1 - 2 * t / 3) ≤ 1 := by nlinarith
  have hl : 1 / 2 ≤ Real.sqrt (1 - 2 * t / 3) := by nlinarith
  unfold minus plus
  refine ⟨by nlinarith, by nlinarith, ?_, ?_, by linarith, by linarith⟩
  · nlinarith [sq_nonneg (1 - Real.sqrt (1 - 2 * t / 3))]
  · nlinarith

end BFGS.Sextic
