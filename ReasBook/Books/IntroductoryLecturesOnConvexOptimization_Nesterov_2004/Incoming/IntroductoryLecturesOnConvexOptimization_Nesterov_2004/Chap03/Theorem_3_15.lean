/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Separation

-- Proof sketch: reduce the bounded side to a compact convex set, apply the appropriate geometric
-- Hahn--Banach strict-separation theorem, and recenter the two strict bounds at an intermediate
-- value `γ`.
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_15.lean
Theorem 3.15. The coordinate form of strong separation for nonempty disjoint closed convex
sets in Euclidean space uses a nonzero normal and one real offset when at least one set is
bounded. The lower side is `Q₂`, and the upper side is `Q₁`. -/
#check (_root_.EuclideanSpace.exists_strict_separator_of_one_bounded :
  ∀ {n : ℕ} (Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin n)))
    (hQ₁_nonempty : Q₁.Nonempty) (hQ₂_nonempty : Q₂.Nonempty)
    (hQ₁_closed : IsClosed Q₁) (hQ₂_closed : IsClosed Q₂)
    (hQ₁_convex : Convex ℝ Q₁) (hQ₂_convex : Convex ℝ Q₂)
    (hdisj : Disjoint Q₁ Q₂)
    (hbounded : Bornology.IsBounded Q₁ ∨ Bornology.IsBounded Q₂),
    ∃ (g : EuclideanSpace ℝ (Fin n)) (_ : g ≠ 0) (γ : ℝ),
      (∀ x ∈ Q₂, inner ℝ g x < γ) ∧ ∀ y ∈ Q₁, γ < inner ℝ g y)
