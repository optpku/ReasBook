/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_5
import ReasLib.Analysis.Convex.SelfConcordance.EpigraphBarrier

/-
Definition 5.4.8.6 lies in the Chapter 5 strict-epigraph logarithmic-barrier domain.

Shared epigraph-barrier declarations:
* `ConvexAnalysis.epigraphLogBarrier` for raw-pair epigraph logarithmic barriers;
* `ConvexAnalysis.epigraphLogBarrier_apply` for their coordinate evaluation;
* `ConvexAnalysis.strictConstrainedEpigraph` for the matching strict-epigraph domain;
* `constrainedEpigraph` from `Chap03/Definition_3_3`, the closed-epigraph owner whose interior
  is the source domain for this barrier.

Best owner abstraction:
* core/canonical: `epigraphLogBarrier (fun x : ℝ ↦ -Real.log x)`.

Primitive data:
* the base function `x ↦ -Real.log x`.

Derived API:
* the source-facing barrier `F₁`;
* its textbook coordinate formula, obtained from `epigraphLogBarrier_apply`.

Source/core/bridge triage:
* source-facing: the textbook barrier `F₁`;
* core/canonical: `epigraphLogBarrier`;
* bridge/view: the specialized evaluation of that owner at `(x, t)`.

The shared epigraph-barrier API supplies both the specialization
`ConvexAnalysis.epigraphLogBarrier (fun x : ℝ ↦ -Real.log x)` for `F₁` and its
coordinate formula `ConvexAnalysis.epigraphLogBarrier_negLog_apply`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_8_6.lean
Definition 5.4.8.6 identifies `F₁` with the epigraph logarithmic barrier specialized to
`x ↦ -log x`. -/
#check (_root_.ConvexAnalysis.epigraphLogBarrier (fun x : ℝ ↦ -Real.log x) : ℝ × ℝ → ℝ)

#check (_root_.ConvexAnalysis.epigraphLogBarrier_negLog_apply :
  ∀ x t : ℝ, _root_.ConvexAnalysis.epigraphLogBarrier (fun y : ℝ ↦ -Real.log y) (x, t) =
    -Real.log x - Real.log (Real.log x + t))
