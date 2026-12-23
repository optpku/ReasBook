/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.Deriv.SecondDerivativeBound

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Lemma_2_2_5.lean
Chapter02 Lemma 2.2.5 of Sun and Yuan's Optimization Theory and Methods. -/
#check (_root_.IsMinOn.neg_deriv_zero_div_le_of_iteratedDeriv_two_le :
    ∀ {φ : ℝ → ℝ} {b M αStar : ℝ},
      ContDiffOn ℝ 2 φ (Set.Icc (0 : ℝ) b) →
      deriv φ 0 < 0 →
      0 < M →
      (∀ α ∈ Set.Icc (0 : ℝ) b, iteratedDeriv 2 φ α ≤ M) →
      αStar ∈ Set.Ioo (0 : ℝ) b →
      IsMinOn φ (Set.Icc (0 : ℝ) b) αStar →
      -deriv φ 0 / M ≤ αStar)
