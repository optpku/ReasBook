/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_89
import ReasLib.Optimization.Optimality.MixedAccuracy

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_90.lean
Definition 7.90. A feasible point `xBar ∈ Q` is an approximate solution with mixed
`(ε, δ)`-accuracy for minimizing `hatF` over `Q` relative to `xStar` when
`hatF xStar ≤ hatF x` for every `x ∈ Q` and `xBar` satisfies the scalar mixed-accuracy
conditions of Definition 7.89 relative to `xStar`. -/
#check (@_root_.IsMixedApproximateSolution :
  {X : Type u} → Set X → (X → ℝ) → X → ℝ → ℝ → X → Prop)

#check (@_root_.IsMixedApproximateSolution.mk :
  ∀ {X : Type u} {Q : Set X} {hatF : X → ℝ} {xStar : X} {ε δ : ℝ} {xBar : X},
    xBar ∈ Q → IsMinOn hatF Q xStar → HasMixedAccuracy hatF xStar ε δ xBar →
      IsMixedApproximateSolution Q hatF xStar ε δ xBar)

#check (@_root_.IsMixedApproximateSolution.feasible :
  ∀ {X : Type u} {Q : Set X} {hatF : X → ℝ} {xStar : X} {ε δ : ℝ} {xBar : X},
    IsMixedApproximateSolution Q hatF xStar ε δ xBar → xBar ∈ Q)

#check (@_root_.IsMixedApproximateSolution.optimal :
  ∀ {X : Type u} {Q : Set X} {hatF : X → ℝ} {xStar : X} {ε δ : ℝ} {xBar : X},
    IsMixedApproximateSolution Q hatF xStar ε δ xBar → IsMinOn hatF Q xStar)

#check (@_root_.IsMixedApproximateSolution.mixedAccuracy :
  ∀ {X : Type u} {Q : Set X} {hatF : X → ℝ} {xStar : X} {ε δ : ℝ} {xBar : X},
    IsMixedApproximateSolution Q hatF xStar ε δ xBar → HasMixedAccuracy hatF xStar ε δ xBar)

#check (@_root_.IsMixedApproximateSolution.optimalFact :
  ∀ {X : Type u} {Q : Set X} {hatF : X → ℝ} {xStar xBar : X} {ε δ : ℝ},
    IsMixedApproximateSolution Q hatF xStar ε δ xBar → Fact (IsMinOn hatF Q xStar))

#check (@_root_.IsMixedApproximateSolution.mixedAccuracyFact :
  ∀ {X : Type u} {Q : Set X} {hatF : X → ℝ} {xStar xBar : X} {ε δ : ℝ},
    IsMixedApproximateSolution Q hatF xStar ε δ xBar → Fact (HasMixedAccuracy hatF xStar ε δ xBar))

#check (@_root_.IsMixedApproximateSolution.epsilon_pos :
  ∀ {X : Type u} {Q : Set X} {hatF : X → ℝ} {xStar xBar : X} {ε δ : ℝ},
    IsMixedApproximateSolution Q hatF xStar ε δ xBar → 0 < ε)

#check (@_root_.IsMixedApproximateSolution.delta_mem_Ioo :
  ∀ {X : Type u} {Q : Set X} {hatF : X → ℝ} {xStar xBar : X} {ε δ : ℝ},
    IsMixedApproximateSolution Q hatF xStar ε δ xBar → δ ∈ Set.Ioo (0 : ℝ) 1)

#check (@_root_.IsMixedApproximateSolution.mixed_accuracy :
  ∀ {X : Type u} {Q : Set X} {hatF : X → ℝ} {xStar xBar : X} {ε δ : ℝ},
    IsMixedApproximateSolution Q hatF xStar ε δ xBar → (1 - δ) * hatF xBar ≤ hatF xStar + ε)

#check (@_root_.isMixedApproximateSolution_iff :
  ∀ {X : Type u} (Q : Set X) (hatF : X → ℝ) (xStar : X) (ε δ : ℝ) (xBar : X),
    IsMixedApproximateSolution Q hatF xStar ε δ xBar ↔
      xBar ∈ Q ∧
        IsMinOn hatF Q xStar ∧
        0 < ε ∧
        δ ∈ Set.Ioo (0 : ℝ) 1 ∧
        (1 - δ) * hatF xBar ≤ hatF xStar + ε)
