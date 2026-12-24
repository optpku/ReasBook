/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import Mathlib.Tactic.Recall

/- Text 1.0.26: the extended real line is formalized by the canonical type `EReal` of real
numbers with adjoined bottom and top elements `⊥` and `⊤`, equipped with the extended order;
the textbook's conventions about indeterminate arithmetic expressions are handled separately when
needed. -/
recall EReal : Type

namespace EReal

/-- Every real number lies strictly between `-∞` and `+∞` in the extended real line. -/
theorem real_strictly_between_infinities (ξ : ℝ) :
    (⊥ : EReal) < (ξ : EReal) ∧ (ξ : EReal) < ⊤ := by
  exact ⟨bot_lt_coe ξ, coe_lt_top ξ⟩

end EReal
