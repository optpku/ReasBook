/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_47

universe u

open scoped StrongConvex

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Assumption_6_2_1.lean
Assumption 6.2.1 requires the primal smooth term `hatf` to belong to `𝒮^0_hatσ(Q₁)`,
the set `S0On hatσ Q₁` of objectives strongly convex on the feasible set `Q₁` at
the specified strictly positive modulus `hatσ`. Definition 3.47 relates this
ambient-norm formulation to the Chapter 2 predicate
`StrongConvexOnWith (normSeminorm ℝ E) hatσ Q₁ hatf`. -/
#check (@_root_.mem_S0On_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q₁ : Set E} {hatσ : ℝ} {hatf : E → ℝ},
    hatf ∈ 𝒮^0_hatσ(Q₁) ↔ 0 < hatσ ∧ StrongConvexOn Q₁ hatσ hatf)

/- Membership forces positivity of the fixed modulus. -/
#check (@_root_.StrongConvexOnClass.mu_pos :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q₁ : Set E} {hatσ : ℝ} {hatf : E → ℝ},
    hatf ∈ 𝒮^0_hatσ(Q₁) → 0 < hatσ)

/- Membership gives strong convexity on the feasible set at the same modulus. -/
#check (@_root_.StrongConvexOnClass.strongConvexOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q₁ : Set E} {hatσ : ℝ} {hatf : E → ℝ},
    hatf ∈ 𝒮^0_hatσ(Q₁) → StrongConvexOn Q₁ hatσ hatf)
