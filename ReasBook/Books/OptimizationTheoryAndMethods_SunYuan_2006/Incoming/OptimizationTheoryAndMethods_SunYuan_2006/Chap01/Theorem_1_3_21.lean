/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Separation

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

#check (_root_.Convex.exists_inner_strict_separation :
  ∀ (S : Set E), IsClosed S → Convex ℝ S → ∀ y : E, y ∉ S →
    ∃ p : E, ∃ α : ℝ, (∀ x ∈ S, inner ℝ p x < α) ∧ α < inner ℝ p y)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_3_21.lean
Sun and Yuan, Theorem 1.3.21. The separating-vector and real supremum forms
extend the textbook's Euclidean formulation to complete real inner-product spaces.
-/
#check (_root_.Convex.exists_nonzero_separating_inner :
  ∀ (S : Set E), S.Nonempty → IsClosed S → Convex ℝ S → ∀ y : E, y ∉ S →
    ∃ p : E, p ≠ 0 ∧ ∃ α : ℝ, α < inner ℝ p y ∧ ∀ x ∈ S, inner ℝ p x ≤ α)

#check (_root_.Convex.exists_nonzero_separating_inner_gt_sSup :
  ∀ (S : Set E), S.Nonempty → IsClosed S → Convex ℝ S → ∀ y : E, y ∉ S →
    ∃ p : E, p ≠ 0 ∧ BddAbove ((fun x : E ↦ inner ℝ p x) '' S) ∧
      inner ℝ p y > sSup ((fun x : E ↦ inner ℝ p x) '' S))

end
