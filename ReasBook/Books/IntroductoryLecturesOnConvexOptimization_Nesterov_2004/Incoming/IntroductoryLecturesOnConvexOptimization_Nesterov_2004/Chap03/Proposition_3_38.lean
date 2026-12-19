/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.StrongConvex

-- Declarations for this item will be appended below by the statement pipeline.

universe u

/- Primary domain: weighted-sum closure for strong convexity on a fixed feasible set in a real
normed space.

Sampled owner-style declarations before refining this file:
* mathlib `StrongConvexOn`
* mathlib `UniformConvexOn.add`
* project `StrongConvexOn.add_convexOn` in `Chap02/Proposition_2_3`
* project `StrongConvexOnWith.nonneg_combo_inter` in `Chap02/Definition_2_14`

Best owner abstraction:
* `StrongConvexOn Q μ f`

Primitive data:
* the common feasible set `Q`
* the two strong-convexity owner hypotheses
* the nonnegative scalar weights

Derived API:
* strong convexity of the weighted sum with modulus `α₁ * μ₁ + α₂ * μ₂`

Source/core/bridge triage:
* bridge/view: this proposition is the same-domain weighted-sum closure rule for the canonical
  owner `StrongConvexOn`; it is not a second owner declaration
-/

/-IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_38.lean-/
#check (StrongConvexOn.nonneg_weighted_add :
  ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set F} {f₁ f₂ : F → ℝ} {μ₁ μ₂ α₁ α₂ : ℝ},
    StrongConvexOn Q μ₁ f₁ →
    StrongConvexOn Q μ₂ f₂ →
    0 ≤ α₁ →
    0 ≤ α₂ →
    StrongConvexOn Q (α₁ * μ₁ + α₂ * μ₂) (α₁ • f₁ + α₂ • f₂))
