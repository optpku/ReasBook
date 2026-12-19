/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_30
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Text_6_1_4_2_Population_Interpretation
import ReasLib.Optimization.ContinuousLocation

open scoped BigOperators

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_16.lean
Definition 6.16 [Chapter6_2.json:42]. For a finite population with positive weights and centers
in a real inner-product space, the smooth approximation uses the regularized dual maximand
with the coordinatewise unit ball Q₂ and the prox-function d₂ given by half the square of the
weighted dual tuple norm. The weighted center pairing gives the dual offset. Separating the
dual maximization by coordinates gives the sum of the one-sided scalar Huber losses at the
distances to the centers, weighted by the population weights.
-/
#check (_root_.ContinuousLocation.smoothApproximation_eq_sum_huberOneSided :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (weights : ContinuousLocationWeights ι) (centers : ι → E)
    (μ : {μ : ℝ // 0 < μ}) (x : E),
    ContinuousLocation.smoothApproximation weights centers μ x =
      ∑ j, (weights j : ℝ) * huberOneSided μ ‖x - centers j‖)

#check (_root_.ContinuousLocation.smoothApproximation :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (weights : ContinuousLocationWeights ι) (centers : ι → E) (μ : {μ : ℝ // 0 < μ}), E → ℝ)

#check (_root_.mem_continuousLocationDualAdmissibleSet_iff :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] (u : ι → E),
    u ∈ continuousLocationDualAdmissibleSet E ↔ ∀ j, ‖u j‖ ≤ 1)

#check (_root_.continuousLocationDualTupleNorm_def :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [Fintype ι]
    (weights : ContinuousLocationWeights ι) (u : ι → E),
    continuousLocationDualTupleNorm E weights u =
      Real.sqrt (∑ j, (weights j : ℝ) * ‖u j‖ ^ (2 : ℕ)))

#check (_root_.continuousLocationDualProxFunction_def :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [Fintype ι]
    (weights : ContinuousLocationWeights ι) (u : ι → E),
    continuousLocationDualProxFunction E weights u =
      (1 / 2 : ℝ) * (continuousLocationDualTupleNorm E weights u) ^ (2 : ℕ))

#check (_root_.huberOneSided : {μ : ℝ // 0 < μ} → ℝ → ℝ)

#check (_root_.huberOneSided_apply :
  ∀ (μ : {μ : ℝ // 0 < μ}) (τ : ℝ),
    huberOneSided μ τ =
      sSup ((fun γ : ℝ ↦ γ * τ - ((μ : ℝ) / 2) * γ ^ (2 : ℕ)) '' Set.Icc (0 : ℝ) 1))

#check (_root_.huberOneSided_eq_piecewise :
  ∀ (μ : {μ : ℝ // 0 < μ}) {τ : ℝ}, 0 ≤ τ →
    huberOneSided μ τ =
      if τ ≤ (μ : ℝ) then τ ^ (2 : ℕ) / (2 * (μ : ℝ)) else τ - (μ : ℝ) / 2)

#check (_root_.continuousLocationSmoothingMap :
  ∀ {ι : Type u} [Fintype ι] (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (weights : ContinuousLocationWeights ι), E →L[ℝ] StrongDual ℝ (ι → E))

#check (_root_.continuousLocationSmoothingMap_apply :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (weights : ContinuousLocationWeights ι) (x : E) (u : ι → E),
    continuousLocationSmoothingMap E weights x u = ∑ j, (weights j : ℝ) * inner ℝ (u j) x)

#check (_root_.ContinuousLocation.centerPenalty :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (weights : ContinuousLocationWeights ι) (centers : ι → E), (ι → E) → ℝ)

#check (_root_.ContinuousLocation.maximand_apply :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (weights : ContinuousLocationWeights ι) (centers : ι → E)
    (μ : {μ : ℝ // 0 < μ}) (x : E) (u : ι → E),
    smoothedPrimalObjectiveMaximand
        (continuousLocationSmoothingMap E weights) (ContinuousLocation.centerPenalty weights centers)
        (continuousLocationDualProxFunction E weights) (μ : ℝ) x u =
      (∑ j, (weights j : ℝ) * inner ℝ (u j) (x - centers j)) -
        (μ : ℝ) * continuousLocationDualProxFunction E weights u)

#check (_root_.ContinuousLocation.smoothApproximation_apply :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (weights : ContinuousLocationWeights ι) (centers : ι → E)
    (μ : {μ : ℝ // 0 < μ}) (x : E),
    ContinuousLocation.smoothApproximation weights centers μ x =
      sSup (smoothedPrimalObjectiveMaximand
          (continuousLocationSmoothingMap E weights) (ContinuousLocation.centerPenalty weights centers)
          (continuousLocationDualProxFunction E weights) (μ : ℝ) x ''
        continuousLocationDualAdmissibleSet E))
