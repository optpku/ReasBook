/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.Theorem_6

namespace BFGS
open QConvergence

theorem logModulus_valid : Modulus logModulus :=
  ⟨fun _ ht => logModulus_pos ht, logModulus_zero⟩

/-- Corollary 7 for every witness of the smooth construction. -/
theorem corollary7 {n : ℕ} {ε R : ℝ} {F : Space n → ℝ} {x : ℕ → Space n}
    (h : SmoothExample ε R logModulus F x) :
    IsSuperlinear x 0 ∧ order x 0 = 1 := by
  obtain ⟨_, _, _, _, run, hu, _⟩ := h
  have hs := run.2.2.2.2
  exact ⟨hs, adjacent_order hs hu⟩

theorem corollary7_exists (n : ℕ) (hn : 2 ≤ n) (ε R : ℝ)
    (he : 0 < ε) (hr : 0 < R) :
    ∃ (F : Space n → ℝ) (x : ℕ → Space n), SmoothExample ε R logModulus F x ∧
      IsSuperlinear x 0 ∧ order x 0 = 1 := by
  obtain ⟨F, x, h⟩ := theorem6 n hn ε R he hr _ logModulus_valid
  exact ⟨F, x, h, corollary7 h⟩

end BFGS
