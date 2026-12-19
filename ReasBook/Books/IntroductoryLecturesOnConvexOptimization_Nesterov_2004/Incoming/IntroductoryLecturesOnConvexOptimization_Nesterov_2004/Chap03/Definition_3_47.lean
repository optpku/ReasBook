/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Mathlib.Tactic.Recall
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_14
import ReasLib.Analysis.Convex.StrongConvex

universe u

open scoped StrongConvex

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_47.lean
Definition 3.47. A real-valued objective `f` belongs to `𝒮^0_μ(Q)` when the specified
modulus `μ` is strictly positive and `f` is strongly convex on the feasible set `Q`.
The predicate `StrongConvexOn Q μ f` includes convexity of `Q` and the quadratic
Jensen inequality with coefficient `μ / 2`. Definition 3.2.2 instead considers
the existence of a positive modulus. -/
#check (@_root_.S0On :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    ℝ → Set E → Set (E → ℝ))

#check (@_root_.StrongConvexOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    Set E → ℝ → (E → ℝ) → Prop)

#check (@_root_.mem_S0On_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {μ : ℝ} {f : E → ℝ},
    f ∈ 𝒮^0_μ(Q) ↔ 0 < μ ∧ StrongConvexOn Q μ f)

#check (@_root_.StrongConvexOnClass.mu_pos :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {μ : ℝ} {f : E → ℝ},
    f ∈ 𝒮^0_μ(Q) → 0 < μ)

#check (@_root_.StrongConvexOnClass.strongConvexOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {μ : ℝ} {f : E → ℝ},
    f ∈ 𝒮^0_μ(Q) → StrongConvexOn Q μ f)

#check (@_root_.StrongConvexOn.mem_S0On :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {μ : ℝ} {f : E → ℝ},
    0 < μ → StrongConvexOn Q μ f → f ∈ 𝒮^0_μ(Q))

/- In Euclidean space `EuclideanSpace ℝ (Fin n)`, the ambient norm-seminorm
specialization of Definition 2.14 gives the same fixed-modulus membership condition.
The equivalence holds on any real normed space. -/
#check (@_root_.strongConvexOnWith_normSeminorm_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOnWith (normSeminorm ℝ E) μ Q f ↔ 0 < μ ∧ StrongConvexOn Q μ f)
