/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_4
import ReasLib.Analysis.Convex.SelfConcordance.EpigraphBarrier

universe u

#check (@_root_.ConvexAnalysis.strictConstrainedEpigraph :
  {E : Type u} → Set E → (E → ℝ) → Set (E × ℝ))

#check (@_root_.ConvexAnalysis.mem_strictConstrainedEpigraph_iff :
  ∀ {E : Type u} {dom : Set E} {f : E → ℝ} {p : E × ℝ},
    p ∈ ConvexAnalysis.strictConstrainedEpigraph dom f ↔ p.1 ∈ dom ∧ f p.1 < p.2)

#check (@_root_.ConvexAnalysis.epigraphLogBarrier :
  {E : Type u} → (E → ℝ) → E × ℝ → ℝ)

#check (@_root_.ConvexAnalysis.epigraphLogBarrier_apply :
  ∀ {E : Type u} (f : E → ℝ) (p : E × ℝ),
    ConvexAnalysis.epigraphLogBarrier f p = f p.1 - Real.log (p.2 - f p.1))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Corollary_5_3_1.lean
Corollary 5.3.1. The strict epigraph objective is the sum of the first-coordinate pullback
of the base objective and the logarithmic barrier of the positive slack. Standard
self-concordance of the base objective suffices.

The chapter uses third derivatives along lines. The chapter's
`IsSelfConcordantOnWith.iff_canonical` identifies that formulation with diagonal third
Fréchet derivatives at the same constant on both the base domain and the strict epigraph.
-/
#check (@_root_.ConvexAnalysis.epigraphLogBarrier_isStandardSelfConcordantOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {f : E → ℝ},
    ConvexAnalysis.IsStandardSelfConcordantOn dom f →
      ConvexAnalysis.IsStandardSelfConcordantOn
        ((WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹'
          ConvexAnalysis.strictConstrainedEpigraph dom f)
        (ConvexAnalysis.epigraphLogBarrier f ∘ WithLp.ofLp))
