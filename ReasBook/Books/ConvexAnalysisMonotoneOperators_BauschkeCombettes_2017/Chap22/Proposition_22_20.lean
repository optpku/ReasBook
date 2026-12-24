/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Data.Real.Basic
import Mathlib.Order.Defs.Unbundled
import Mathlib.Order.Directed

-- Mathlib recall: `Prod.instPartialOrder` and `Prod.mk_le_mk` realize the textbook relation
-- `\preceq` on `ℝ²` as the canonical coordinatewise order on `ℝ × ℝ`.

/-- Helper for Proposition 22.20: the canonical coordinatewise order on `ℝ × ℝ` is not total. -/
theorem real_plane_coordinatewise_order_not_total :
    ¬ Std.Total ((· ≤ ·) : (ℝ × ℝ) → (ℝ × ℝ) → Prop) := by
  intro h
  rcases h.total ((0 : ℝ), 1) (1, 0) with h01 | h10
  · exact (not_le_of_gt zero_lt_one) h01.2
  · exact (not_le_of_gt zero_lt_one) h10.1

/-- Proposition 22.20: `(ℝ², \preceq)` is directed and partially ordered, but not totally
ordered, where `\preceq` is the canonical coordinatewise order on `ℝ × ℝ`. -/
theorem real_plane_coordinatewise_order_structure :
    IsDirectedOrder (ℝ × ℝ) ∧
      IsPartialOrder (ℝ × ℝ) ((· ≤ ·) : (ℝ × ℝ) → (ℝ × ℝ) → Prop) ∧
      ¬ IsTotal (ℝ × ℝ) ((· ≤ ·) : (ℝ × ℝ) → (ℝ × ℝ) → Prop) := by
  -- Directedness comes from taking coordinatewise maxima.
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun a b ↦ ?_⟩
    refine ⟨(max a.1 b.1, max a.2 b.2), ?_, ?_⟩
    · exact ⟨le_max_left _ _, le_max_left _ _⟩
    · exact ⟨le_max_right _ _, le_max_right _ _⟩
  -- The canonical product-order instance supplies the partial-order structure.
  · exact inferInstance
  · exact real_plane_coordinatewise_order_not_total
