/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.Duality.SwitchingParameters

open ReasLib.Optimization.Duality

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Lemma_6_2_4.lean
Lemma 6.2.4: if the switching-parameter sequence attached to `α_k` satisfies the contraction
rule `parameters_{k+1} = (1 - τ_k) parameters_k`, then for every `k ≥ 0`,
`α_{k+1} = (1 - τ_k) α_{k-1}`. -/
#check (_root_.ReasLib.Optimization.Duality.switchingParameters.succ_eq_one_sub_mul_pred :
    ∀ (α : Set.Ici (-1 : ℤ) → ℝ) (τ : ℕ → ℝ),
      (∀ j : ℕ, switchingParameters α (j + 1) = (1 - τ j) • switchingParameters α j) →
      ∀ k : ℕ, α (switchingParameters.succIndex k) =
        (1 - τ k) * α (switchingParameters.predIndex k))
