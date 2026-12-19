/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_1_4
import ReasLib.Analysis.Convex.Separation
import ReasLib.Analysis.Convex.ClosedWithTopFunction

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_4.lean
Theorem 3.1.4. For a `WithTop ℝ`-valued function, `ClosedConvexFunction f` states that its
constrained epigraph on its effective domain is closed and convex. Each weak sublevel set
at a real height is closed and convex. -/
#check (_root_.ClosedConvexFunction.isClosed_convex_sublevelSet :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {f : X → WithTop ℝ} (hf : ClosedConvexFunction f) (β : ℝ),
    IsClosed {x | f x ≤ (β : WithTop ℝ)} ∧ Convex ℝ {x | f x ≤ (β : WithTop ℝ)})

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_4_1.lean
Theorem 3.1.4.1. Two disjoint nonempty closed convex sets in Euclidean space, at least one
of which is bounded, admit strict separation by an affine hyperplane with a nonzero normal.
The coordinate statement is the chapter theorem also referenced as Theorem 3.15. -/
#check (_root_.EuclideanSpace.exists_strict_separator_of_one_bounded :
  ∀ {n : ℕ} (Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin n)))
    (hQ₁_nonempty : Q₁.Nonempty) (hQ₂_nonempty : Q₂.Nonempty)
    (hQ₁_closed : IsClosed Q₁) (hQ₂_closed : IsClosed Q₂)
    (hQ₁_convex : Convex ℝ Q₁) (hQ₂_convex : Convex ℝ Q₂)
    (hdisj : Disjoint Q₁ Q₂)
    (hbounded : Bornology.IsBounded Q₁ ∨ Bornology.IsBounded Q₂),
    ∃ (g : EuclideanSpace ℝ (Fin n)) (_ : g ≠ 0) (γ : ℝ),
      (∀ x ∈ Q₂, inner ℝ g x < γ) ∧ ∀ y ∈ Q₁, γ < inner ℝ g y)
