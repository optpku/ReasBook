/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Algorithm_12_2_2
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_2_1
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_3.KKTBridge
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Sequences

open Filter

noncomputable section

section Chapter12Theorem1223

variable {n m : ℕ}

/-- Helper for Chapter12 Theorem 12.2.3: the objective gradient field is continuous under the
global `C¹` hypothesis on `problem.objective`. -/
lemma objectiveGradient_continuous
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective) :
    Continuous (gradient problem.objective) := by
  -- A global `C¹` objective has a continuous derivative field, and the Riesz isometry turns
  -- that derivative into the Euclidean gradient.
  have hGradientAux :
      Continuous
        (fun x : WilsonHanPowellPoint n ↦
          (InnerProductSpace.toDual ℝ (WilsonHanPowellPoint n)).symm
            (fderiv ℝ problem.objective x)) :=
    (InnerProductSpace.toDual ℝ (WilsonHanPowellPoint n)).symm.continuous.comp
      (hObjectiveC1.continuous_fderiv one_ne_zero)
  change
    Continuous
      (fun x : WilsonHanPowellPoint n ↦
        (InnerProductSpace.toDual ℝ (WilsonHanPowellPoint n)).symm
          (fderiv ℝ problem.objective x))
  exact hGradientAux

/-- Helper for Chapter12 Theorem 12.2.3: the Jacobian matrix field
`x ↦ problem.constraintGradientMatrix x` is continuous under the global `C¹` hypotheses on the
constraint components. -/
lemma whp_constraintGradientMatrix_continuous
    (problem : EqualityConstrainedProblem n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i)) :
    Continuous problem.constraintGradientMatrix := by
  -- Each matrix entry is one coordinate of a continuous gradient field.
  refine continuous_pi fun row ↦ ?_
  refine continuous_pi fun col ↦ ?_
  have hConstraintGradient :
      Continuous (gradient (problem.constraint col)) := by
    have hGradientAux :
        Continuous
          (fun x : WilsonHanPowellPoint n ↦
            (InnerProductSpace.toDual ℝ (WilsonHanPowellPoint n)).symm
              (fderiv ℝ (problem.constraint col) x)) :=
      (InnerProductSpace.toDual ℝ (WilsonHanPowellPoint n)).symm.continuous.comp
        ((hConstraintC1 col).continuous_fderiv one_ne_zero)
    change
      Continuous
        (fun x : WilsonHanPowellPoint n ↦
          (InnerProductSpace.toDual ℝ (WilsonHanPowellPoint n)).symm
            (fderiv ℝ (problem.constraint col) x))
    exact hGradientAux
  have hCoordinateContinuous :
      Continuous (fun x : WilsonHanPowellPoint n ↦ (gradient (problem.constraint col) x) row) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) row).comp hConstraintGradient
  -- Rewrite the chosen gradient coordinate back to the Jacobian entry.
  simpa [EqualityConstrainedProblem.constraintGradientMatrix_apply] using
    hCoordinateContinuous

end Chapter12Theorem1223
