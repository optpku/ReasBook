/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_19

universe u

/- Theorem 3.24 lies in the chapter's common-subdifferential / convex-analysis domain.

Related formulations:
- `constrainedSubdifferential` in `Definition_3_1_5`, the earlier source-facing owner for
  subgradients on a set;
- `commonRegularSubdifferential` and `mem_commonRegularSubdifferential_iff` in
  `Definition_3_1_5_4`, the common owner abstraction already used elsewhere in the chapter;
- `eq_add_inner_of_mem_commonRegularSubdifferential` in `Theorem_3_1_19`;
- `map_segment_eq_of_commonRegularSubdifferential_nonempty` in `Theorem_3_1_19`.

For a real-valued function `f`, `commonRegularSubdifferentialOn X f` uses
`commonRegularSubdifferential` on the pointwise lift to `WithTop ℝ`. The typed checks below
reuse the canonical affine increment and segment interpolation theorems on real inner-product
spaces. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_24.lean
Theorem 3.24 (1): every common subgradient gives the affine increment formula on `X`. -/
#check (@_root_.eq_add_inner_of_mem_commonRegularSubdifferential :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Set V} {f : V → ℝ} {g x0 x1 : V},
    g ∈ commonRegularSubdifferentialOn X f → x0 ∈ X → x1 ∈ X →
      f x1 = f x0 + inner ℝ g (x1 - x0))

/- Theorem 3.24 (2): if the common regular subdifferential is nonempty, then the function is
affine on every segment contained in `X`. -/
#check (@_root_.map_segment_eq_of_commonRegularSubdifferential_nonempty :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Set V} {f : V → ℝ},
    Convex ℝ X → (commonRegularSubdifferentialOn X f).Nonempty →
      ∀ {x0 x1 : V}, x0 ∈ X → x1 ∈ X → ∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
        f ((1 - α) • x0 + α • x1) = (1 - α) * f x0 + α * f x1)
