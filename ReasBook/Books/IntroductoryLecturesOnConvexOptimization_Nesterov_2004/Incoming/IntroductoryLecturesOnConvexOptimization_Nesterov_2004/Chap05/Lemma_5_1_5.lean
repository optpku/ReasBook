/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_21
import ReasLib.Analysis.Convex.SelfConcordantAuxiliary

open scoped SelfConcordantAuxiliaryFunction

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Lemma_5_1_5.lean
Lemma 5.1.5 bounds the self-concordant auxiliary function `ω` on `[0, ∞)`
between `t² / (2 * (1 + (2 / 3) t))` and `t² / (2 + t)`.
-/
#check (_root_.selfConcordantOmega_bounds :
    ∀ {t : ℝ} (ht : 0 ≤ t),
    let tω := selfConcordantOmegaArg 1 t (by
      have h : -1 < ((1 : NNReal) : ℝ) * t := neg_one_lt_mf_mul_of_nonneg ht
      simpa using h)
    t ^ 2 / (2 * (1 + (2 / 3 : ℝ) * t)) ≤ ω tω ∧
      ω tω ≤ t ^ 2 / (2 + t))

/- On `[0, 1)`, the companion function `ω_*` lies between
`τ² / (2 - τ)` and `τ² / (2 * (1 - τ))`. -/
#check (_root_.selfConcordantOmegaStar_bounds :
    ∀ {τ : ℝ}, 0 ≤ τ → ∀ (hτ1 : τ < 1),
    let τω := selfConcordantOmegaStarArg 1 τ (by simpa using hτ1)
    τ ^ 2 / (2 - τ) ≤ ω_* τω ∧
      ω_* τω ≤ τ ^ 2 / (2 * (1 - τ)))

#check (_root_.selfConcordantOmega_simpleLower_le_refined :
    ∀ {t : ℝ}, 0 ≤ t →
    t ^ 2 / (2 * (1 + t)) ≤
      t ^ 2 / (2 * (1 + (2 / 3 : ℝ) * t)))

#check (_root_.omegaIntermediateLowerBoundRaw :
    ∀ {t : ℝ}, 0 ≤ t →
    t ^ 2 / (2 * (1 + (2 / 3 : ℝ) * t)) ≤ t - Real.log (1 + t))

#check (_root_.selfConcordantOmega_upperBound_formula :
    ∀ {t : ℝ}, 0 ≤ t →
    t - Real.log (1 + t) ≤ t ^ 2 / (2 + t))

#check (_root_.selfConcordantOmegaStar_lowerBound_formula :
    ∀ {τ : ℝ}, 0 ≤ τ → τ < 1 →
    τ ^ 2 / (2 - τ) ≤ -τ - Real.log (1 - τ))

#check (_root_.omegaStarUpperBoundRaw :
    ∀ {τ : ℝ}, 0 ≤ τ → τ < 1 →
    -τ - Real.log (1 - τ) ≤ τ ^ 2 / (2 * (1 - τ)))
