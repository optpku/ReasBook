/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.StrongConvex

-- Declarations for this item will be appended below by the statement pipeline.

/- Text 6.4.5 records the strong-convexity assumption for conditional gradients.

Primary domain:
- strong convexity of a real-valued regularizer on a feasible set, expressed through the standard
  quadratic segment upper bound.

Sampled owner-style declarations:
- `StrongConvexOn` from mathlib;
- `strongConvexOn_iff_quadratic_jensen_bound` and
  `exists_pos_strongConvexOn_iff_quadratic_jensen_bound` in `ReasLib.Analysis.Convex.StrongConvex`;
- `𝒮^0_μ(Q)` / `StrongConvexOn Q μ f` in `Nesterov.Chap03.Definition_3_47`.

Best owner abstraction:
- source-facing: the positive-modulus strong-convexity assumption used in the text;
- core/canonical: `StrongConvexOn Q μ f`;
- bridge/view: `exists_pos_strongConvexOn_iff_quadratic_jensen_bound`.

Primitive data:
- a feasible set `Q`;
- a real-valued function `Ψ` on the ambient space.

Derived API:
- convexity of `Q` together with the segment inequality;
- the equivalent canonical owner expression `∃ μ > 0, StrongConvexOn Q μ Ψ`.

Source/core/bridge triage:
- source-facing: Text 6.4.5's standing assumption for the accelerated conditional-gradient regime;
- core/canonical: `StrongConvexOn`;
- bridge/view: the equivalence between the textbook segment inequality and positive-modulus
  strong convexity.

The shared equivalence expresses the standing strong-convexity assumption in both forms. -/

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Text_6_4_5_Strong_Convexity_Accelerates_Conditional_Gradients.lean
Text 6.4.5-Strong Convexity Accelerates Conditional Gradients: the standing assumption for the
composite conditional-gradient regime is that `Ψ` is strongly convex on the feasible set `Q`,
which means exactly that `Q` is convex and there exists a positive constant `σΨ` such that for
all `x, y ∈ Q` and all `τ ∈ [0,1]`,
`Ψ (τ • x + (1 - τ) • y) ≤ τ * Ψ x + (1 - τ) * Ψ y - (σΨ / 2) * τ * (1 - τ) * ‖x - y‖ ^ 2`.
This is the curvature assumption used later for the faster rate of method `(6.4.12)`. -/
#check (_root_.exists_pos_strongConvexOn_iff_quadratic_jensen_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ},
    (∃ μ > 0, StrongConvexOn Q μ f) ↔
      Convex ℝ Q ∧
        ∃ μ > 0,
          ∀ x ∈ Q, ∀ y ∈ Q, ∀ α ∈ Set.Icc (0 : ℝ) 1,
            f (α • x + (1 - α) • y) ≤
              α * f x + (1 - α) * f y -
                (μ / 2) * α * (1 - α) * ‖x - y‖ ^ (2 : ℕ))
