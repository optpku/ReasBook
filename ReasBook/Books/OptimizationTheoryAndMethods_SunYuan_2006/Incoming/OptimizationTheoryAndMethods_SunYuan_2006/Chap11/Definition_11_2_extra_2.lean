/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.EqualityConstrained.GeneralizedElimination
import ReasLib.Optimization.LineSearch.FeasibleStep

open scoped Gradient

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Definition_11_2_extra_2.lean
The split of the nonsingular matrix `S` into basic and nonbasic blocks and the
exact constraint-solving map underlie the reduced minimization in (11.2.31)
and the reduced-gradient formulas (11.2.32)–(11.2.33).
-/
#check (_root_.EqualityConstrained.GeneralizedEliminationMethod : ℕ → ℕ → Type)

#check (_root_.EqualityConstrained.GeneralizedEliminationGeometry : ℕ → ℕ → Type)

#check (_root_.EqualityConstrained.GeneralizedEliminationMethod.reducedGradient_eq_nonbasicStationarityResidual :
  ∀ {n m : ℕ}
    (M : EqualityConstrained.GeneralizedEliminationMethod n m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (wN : EuclideanSpace ℝ (Fin (n - m)))
    (lam : EuclideanSpace ℝ (Fin m))
    (hPhiBar : DifferentiableAt ℝ M.phiBar wN)
    (hf : DifferentiableAt ℝ f (M.graphPoint wN))
    (hc : DifferentiableAt ℝ M.constraint (M.graphPoint wN))
    (hNonsingular :
      IsUnit
        (M.basicBlock.transpose *
          (EqualityConstrained.constraintJacobian M.constraint
            (M.graphPoint wN)).transpose))
    (hMultiplier : M.multiplierEquation f wN lam),
    M.reducedGradient f wN =
      Matrix.toEuclideanLin M.nonbasicBlock.transpose
        (gradient f (M.graphPoint wN) -
          Matrix.toEuclideanLin
            (EqualityConstrained.constraintJacobian M.constraint
              (M.graphPoint wN)).transpose lam))

/- The companion reduced-space search in Algorithm 11.2.3 uses feasible gradient
descent directions and exact steps over positive feasible parameters. -/
#check (_root_.LineSearch.IsFeasibleGradientDescent :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → Set E → E → Prop)

#check (_root_.LineSearch.IsFeasibleExactStep :
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E],
    (E → ℝ) → Set E → E → E → ℝ → Prop)
