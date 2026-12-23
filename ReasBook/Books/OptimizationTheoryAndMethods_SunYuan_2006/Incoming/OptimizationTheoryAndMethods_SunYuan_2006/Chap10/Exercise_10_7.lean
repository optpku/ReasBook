/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_6_extra_1
import ReasLib.Analysis.Convex.AbsLogSumExp
import ReasLib.Optimization.Constraints.LogSumExpPenalty

open scoped BigOperators
open ReasLib.Analysis.Convex (logSumExpAbs centeredLogSumExpAbs)
open ReasLib.Optimization.Constraints (MixedConstraintProblem MixedPenalty)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Exercise_10_7.lean
The log-sum-exp approximation of the largest absolute coordinate of the signed violation
gives a penalty objective with arbitrary real weight. The signed violation keeps equality
coordinates and takes the minimum with zero on inequality coordinates. Subtracting `log m`
from the kernel makes it a strong distance function and gives a bundled exact penalty for
positive weights. The two objectives differ by the constant offset `σ * log m`.
-/
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.logSumExpPenalty_apply :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m) (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)),
    MixedConstraintProblem.logSumExpPenalty problem σ x =
      problem.objective x + σ * Real.log (∑ i : Fin m, Real.exp |c⁽-⁾[problem] x i|))

#check (@_root_.ReasLib.Analysis.Convex.logSumExpAbs :
  ∀ {m : ℕ}, EuclideanSpace ℝ (Fin m) → ℝ)
#check (@_root_.ReasLib.Analysis.Convex.logSumExpAbs_eq :
  ∀ {m : ℕ} (c : EuclideanSpace ℝ (Fin m)),
    logSumExpAbs c = Real.log (∑ i : Fin m, Real.exp |c i|))
#check (@_root_.ReasLib.Analysis.Convex.logSumExpAbs_zero :
  ∀ {m : ℕ}, logSumExpAbs (0 : EuclideanSpace ℝ (Fin m)) = Real.log (m : ℝ))
#check (@_root_.ReasLib.Analysis.Convex.abs_apply_le_logSumExpAbs :
  ∀ {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (i : Fin m), |c i| ≤ logSumExpAbs c)
#check (@_root_.ReasLib.Analysis.Convex.centeredLogSumExpAbs :
  ∀ {m : ℕ}, EuclideanSpace ℝ (Fin m) → ℝ)
#check (@_root_.ReasLib.Analysis.Convex.centeredLogSumExpAbs_eq :
  ∀ {m : ℕ} (c : EuclideanSpace ℝ (Fin m)),
    centeredLogSumExpAbs c = logSumExpAbs c - Real.log (m : ℝ))
#check (@_root_.ReasLib.Analysis.Convex.centeredLogSumExpAbs_zero :
  ∀ {m : ℕ}, centeredLogSumExpAbs (0 : EuclideanSpace ℝ (Fin m)) = 0)
#check (@_root_.ReasLib.Analysis.Convex.exp_abs_smul_add_apply_le_mul_rpow :
  ∀ {m : ℕ} {a b : ℝ}, 0 ≤ a → 0 ≤ b → ∀ (x y : EuclideanSpace ℝ (Fin m)) (i : Fin m),
    Real.exp |(a • x + b • y) i| ≤ (Real.exp |x i|) ^ a * (Real.exp |y i|) ^ b)
#check (@_root_.ReasLib.Analysis.Convex.sumExpAbs_smul_add_le :
  ∀ {m : ℕ} {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ (x y : EuclideanSpace ℝ (Fin m)),
    (∑ i : Fin m, Real.exp |(a • x + b • y) i|) ≤
      (∑ i : Fin m, Real.exp |x i|) ^ a * (∑ i : Fin m, Real.exp |y i|) ^ b)
#check (@_root_.ReasLib.Analysis.Convex.sumExpAbs_pos :
  ∀ {m : ℕ}, 0 < m → ∀ (c : EuclideanSpace ℝ (Fin m)), 0 < ∑ i : Fin m, Real.exp |c i|)
#check (@_root_.ReasLib.Analysis.Convex.convexOn_univ_logSumExpAbs :
  ∀ {m : ℕ}, ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin m))) logSumExpAbs)
#check (@_root_.ReasLib.Analysis.Convex.inv_card_mul_l1Norm_le_centeredLogSumExpAbs :
  ∀ {m : ℕ} {c : EuclideanSpace ℝ (Fin m)}, 0 < m →
    (m : ℝ)⁻¹ * ‖c‖₁ ≤ centeredLogSumExpAbs c)
#check (@_root_.ReasLib.Analysis.Convex.instIsStrongDistanceFunctionCenteredLogSumExpAbs :
  ∀ {m : ℕ}, IsStrongDistanceFunction (centeredLogSumExpAbs : EuclideanSpace ℝ (Fin m) → ℝ))

#check (@_root_.ReasLib.Optimization.Constraints.MixedPenalty.logSumExp :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m) (σ : ℝ), 0 < σ → MixedPenalty problem)
#check (@_root_.ReasLib.Optimization.Constraints.MixedPenalty.logSumExp_apply :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m) (σ : ℝ) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin n)),
    (MixedPenalty.logSumExp problem σ hσ).toFun x =
      problem.objective x + σ * centeredLogSumExpAbs (c⁽-⁾[problem] x))
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.logSumExpPenalty :
  ∀ {n m : ℕ}, StandardPenaltyProblem n m → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.logSumExpPenalty_eq_nonsmoothExactPenalty_add_log_card :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m) (σ : ℝ),
    MixedConstraintProblem.logSumExpPenalty problem σ =
      fun x ↦ problem.nonsmoothExactPenalty centeredLogSumExpAbs σ x + σ * Real.log (m : ℝ))
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.logSumExpPenalty_eq_logSumExp_add_log_card :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m) (σ : ℝ) (hσ : 0 < σ),
    MixedConstraintProblem.logSumExpPenalty problem σ =
      fun x ↦ (MixedPenalty.logSumExp problem σ hσ).toFun x + σ * Real.log (m : ℝ))
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.logSumExpPenalty_eq_objective_add_log_card_of_mem :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m) (σ : ℝ) {x : EuclideanSpace ℝ (Fin n)},
    x ∈ problem → MixedConstraintProblem.logSumExpPenalty problem σ x =
      problem.objective x + σ * Real.log (m : ℝ))
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.abs_constraintViolation_le_logSumExpAbs :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m),
    |c⁽-⁾[problem] x i| ≤ logSumExpAbs (c⁽-⁾[problem] x))
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.logSumExpPenalty_eq_objective_add_log_card_of_violation_zero :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m) (σ : ℝ) {x : EuclideanSpace ℝ (Fin n)},
    c⁽-⁾[problem] x = 0 → MixedConstraintProblem.logSumExpPenalty problem σ x =
      problem.objective x + σ * Real.log (m : ℝ))
