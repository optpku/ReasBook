/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.Theorem_10
import Book.Corollary_7

namespace BFGS
open QConvergence

/-- Corollary 11 for every witness of the fixed polynomial construction. -/
theorem corollary11 {R : ℝ} {x : ℕ → Space 2} (h : SexticRun R logModulus x) :
    IsSuperlinear x 0 ∧ order x 0 = 1 := by
  obtain ⟨run, _, s, hi, hu, _⟩ := h
  have hs := run.2.2.2.2
  exact ⟨hs, fixed_sextic_order hs hi hu⟩

theorem corollary11_exists (R : ℝ) (hr : 0 < R) :
    ∃ x, SexticRun R logModulus x ∧ IsSuperlinear x 0 ∧ order x 0 = 1 := by
  obtain ⟨x, h⟩ := theorem10.2 R hr _ logModulus_valid
  exact ⟨x, h, corollary11 h⟩

end BFGS
