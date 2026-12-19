/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_14
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_27
import ReasLib.Analysis.Convex.EntropyRegularization

open scoped BigOperators StandardSimplex

#check (_root_.entropyRegularizedSimplexObjective :
  (m : ℕ+) → {μ : ℝ // 0 < μ} → EuclideanSpace ℝ (Fin (m : ℕ)) →
    Δ[m] → ℝ)

#check (_root_.entropyRegularizedSimplexObjective_apply :
  ∀ (m : ℕ+) (μ : {μ : ℝ // 0 < μ}) (s : EuclideanSpace ℝ (Fin (m : ℕ))) (u : Δ[m]),
    entropyRegularizedSimplexObjective m μ s u =
      ∑ j : Fin (m : ℕ), u j * s j - (μ : ℝ) * ∑ j : Fin (m : ℕ), u j * Real.log (u j))

#check (_root_.entropySimplexSoftmaxDenominator :
  (m : ℕ+) → {μ : ℝ // 0 < μ} → EuclideanSpace ℝ (Fin (m : ℕ)) → ℝ)

#check (_root_.entropySimplexSoftmaxDenominator_pos :
  ∀ (m : ℕ+) (μ : {μ : ℝ // 0 < μ}) (s : EuclideanSpace ℝ (Fin (m : ℕ))),
    0 < entropySimplexSoftmaxDenominator m μ s)

#check (_root_.entropySimplexSoftmax_mem_stdSimplex :
  ∀ (m : ℕ+) (μ : {μ : ℝ // 0 < μ}) (s : EuclideanSpace ℝ (Fin (m : ℕ))),
    (fun j : Fin (m : ℕ) ↦
      Real.exp (s j / (μ : ℝ)) / entropySimplexSoftmaxDenominator m μ s) ∈
        Δ[m])

#check (_root_.entropySimplexSoftmax :
  (m : ℕ+) → {μ : ℝ // 0 < μ} → EuclideanSpace ℝ (Fin (m : ℕ)) → Δ[m])

#check (_root_.entropySimplexSoftmax_apply :
  ∀ (m : ℕ+) (μ : {μ : ℝ // 0 < μ}) (s : EuclideanSpace ℝ (Fin (m : ℕ))) (j : Fin (m : ℕ)),
    entropySimplexSoftmax m μ s j =
      Real.exp (s j / (μ : ℝ)) / entropySimplexSoftmaxDenominator m μ s)

#check (_root_.entropySimplexSoftmax_pos :
  ∀ (m : ℕ+) (μ : {μ : ℝ // 0 < μ}) (s : EuclideanSpace ℝ (Fin (m : ℕ))) (j : Fin (m : ℕ)),
    0 < entropySimplexSoftmax m μ s j)

#check (_root_.eta_sub_entropyRegularizedSimplexObjective_eq_softmax_weighted_kl :
  ∀ (m : ℕ+) (μ : {μ : ℝ // 0 < μ}) (s : EuclideanSpace ℝ (Fin (m : ℕ))) (u : Δ[m]),
    η μ s - entropyRegularizedSimplexObjective m μ s u =
      (μ : ℝ) * ∑ j : Fin (m : ℕ), entropySimplexSoftmax m μ s j *
        InformationTheory.klFun (u j / entropySimplexSoftmax m μ s j))

#check (_root_.softmax_weighted_kl_eq_zero_iff :
  ∀ (m : ℕ+) (μ : {μ : ℝ // 0 < μ}) (s : EuclideanSpace ℝ (Fin (m : ℕ))) (u : Δ[m]),
    (∑ j : Fin (m : ℕ), entropySimplexSoftmax m μ s j *
        InformationTheory.klFun (u j / entropySimplexSoftmax m μ s j) = 0) ↔
      u = entropySimplexSoftmax m μ s)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Lemma_6_4.lean
A simplex point maximizes the entropy-regularized linear functional at positive temperature
exactly when it is the normalized exponential point.
-/
#check (_root_.entropyRegularizedSimplexObjective_isMaxOn_iff :
  ∀ (m : ℕ+) (μ : {μ : ℝ // 0 < μ}) (s : EuclideanSpace ℝ (Fin (m : ℕ))) (u : Δ[m]),
    IsMaxOn (entropyRegularizedSimplexObjective m μ s) Set.univ u ↔
      u = entropySimplexSoftmax m μ s)

#check (_root_.entropyRegularizedSimplexObjective_softmax_eq_value :
  ∀ (m : ℕ+) (μ : {μ : ℝ // 0 < μ}) (s : EuclideanSpace ℝ (Fin (m : ℕ))),
    entropyRegularizedSimplexObjective m μ s (entropySimplexSoftmax m μ s) =
      η μ s)
