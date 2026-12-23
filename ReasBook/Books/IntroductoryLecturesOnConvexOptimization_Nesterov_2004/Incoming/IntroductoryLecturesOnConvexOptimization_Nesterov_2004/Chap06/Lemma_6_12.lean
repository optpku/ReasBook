/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.PrimalDualGap

-- Declarations for this item will be appended below by the statement pipeline.

universe u v

-- Proof sketch: the inequalities `φ uBar ≤ fμ₂ xBar ≤ f xBar` give the lower bound
-- `0 ≤ f xBar - φ uBar`. The local estimate for `fμ₂` at `xBar` bounds the smoothing defect
-- `f xBar - fμ₂ xBar` by `μ₂ * D₂`; adding the assumed residual smoothed gap bound
-- `fμ₂ xBar - φ uBar ≤ r` gives the upper bound
-- `f xBar - φ uBar ≤ μ₂ * D₂ + r`.
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Lemma_6_12.lean
Lemma 6.12: if `fμ₂` satisfies the local lower smoothing bound
`f xBar - μ₂ D₂ ≤ fμ₂ xBar`, if
`φ uBar ≤ fμ₂ xBar ≤ f xBar`, and if the residual smoothed gap `fμ₂ xBar - φ uBar` is bounded
above by `r`, then the raw primal-dual gap at `(xBar, uBar)` lies in the interval
`[0, μ₂ D₂ + r]`. -/
#check (@_root_.ReasLib.Optimization.Duality.gap_mem_Icc_of_smoothed_lower_approximation :
    ∀ {Q₁ : Type u} {Q₂ : Type v}
      {f fμ₂ : Q₁ → ℝ} {φ : Q₂ → ℝ} {μ₂ D₂ r : ℝ}
      {xBar : Q₁} {uBar : Q₂},
      f xBar - μ₂ * D₂ ≤ fμ₂ xBar →
      φ uBar ≤ fμ₂ xBar →
      fμ₂ xBar - φ uBar ≤ r →
      fμ₂ xBar ≤ f xBar →
      f xBar - φ uBar ∈ Set.Icc 0 (μ₂ * D₂ + r))
