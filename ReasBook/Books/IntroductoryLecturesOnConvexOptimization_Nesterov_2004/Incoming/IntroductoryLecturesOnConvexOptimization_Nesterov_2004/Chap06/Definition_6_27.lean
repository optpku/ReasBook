/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Proposition_6_23
import ReasLib.Analysis.Convex.LogSumExp

open scoped BigOperators

universe v

/- Definition 6.27 lies in Chapter 6's finite-family log-sum-exp / entropy-smoothing domain.

Primary domain:
- the textbook log-sum-exp potential `η(u)` on a finite score family.

Related declarations:
- `η` in `ReasLib.Analysis.Convex.LogSumExp`, the shared definition of the textbook log-sum-exp
  potential;
- `eta_apply` in the same module, the coordinate formula for that potential;
- `eta_eq_coordinateMaximum_add_eta_centered`, checked in `Chap06/Proposition_6_23`, the chapter's stable
  max-shift identity for the same log-sum-exp potential;
- `smoothMaxInnerApproximation` in `Chap07/Definition_7_42`, the later affine-score smoothing
  owner built from the same log-sum-exp pattern;
- `logSumExpMaxEigenvalueSmoothing` in `Chap06/Definition_6_47`, the later Chapter 6 smoothing
  owner using the same positive-parameter surface.

Primitive data:
- a finite index type `ι`;
- the positive smoothing parameter `μ : {μ : ℝ // 0 < μ}`;
- the score vector `u : EuclideanSpace ℝ ι`.

Derived API:
- the coordinate formula `eta_apply`.

Proposition 6.23 uses the same shared potential at the positive-parameter layer.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_27.lean
Definition 6.27: the textbook finite-family log-sum-exp potential is the canonical shared
function `η` for a positive smoothing parameter and a finite score family. -/
#check (_root_.η : ∀ {ι : Type v} [Fintype ι],
  {μ : ℝ // 0 < μ} → EuclideanSpace ℝ ι → ℝ)

/- Evaluating `η` gives the textbook positive-parameter log-sum-exp formula. -/
#check (_root_.eta_apply : ∀ {ι : Type v} [Fintype ι]
  (μ : {μ : ℝ // 0 < μ}) (u : EuclideanSpace ℝ ι),
    η μ u = (μ : ℝ) * Real.log (∑ j : ι, Real.exp (u j / (μ : ℝ))))
