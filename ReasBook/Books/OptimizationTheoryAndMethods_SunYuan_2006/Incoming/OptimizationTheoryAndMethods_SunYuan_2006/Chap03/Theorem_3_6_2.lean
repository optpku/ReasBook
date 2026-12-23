/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_6_extra_2
import ReasLib.Analysis.Calculus.FDeriv.Inverse
import ReasLib.Optimization.Algorithms.Newton.Convergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.Basic

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Theorem_3_6_2.lean

For a regular zero xStar of a Euclidean self-map F in the sense of (A1)–(A3),
and 0 ≤ η < t < 1, one positive radius works for all inexact Newton sequences
whose forcing terms satisfy ηSeq k ≤ η. An initial iterate in the closed ball
of that radius gives convergence to xStar, with rate factor at most t in the
source norm y ↦ ‖fderiv ℝ F xStar y‖ at every step.
-/
#check (_root_.inexactNewton_converges_linearly : ∀ {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (η t : ℝ)
    (h_regular : IsRegularZero F xStar)
    (hη_nonneg : 0 ≤ η)
    (hη_lt_t : η < t)
    (ht_lt_one : t < 1),
    ∃ ε > 0, ∀ x s r : ℕ → EuclideanSpace ℝ (Fin n), ∀ ηSeq : ℕ → ℝ,
      ‖x 0 - xStar‖ ≤ ε →
      IsInexactNewtonSequence F x s r ηSeq →
      (∀ k : ℕ, ηSeq k ≤ η) →
      InexactNewtonLinearConvergence F xStar t x)
