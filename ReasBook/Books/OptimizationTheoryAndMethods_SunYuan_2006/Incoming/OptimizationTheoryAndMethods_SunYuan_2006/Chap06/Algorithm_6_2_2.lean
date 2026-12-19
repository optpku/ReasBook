/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.BFGS.CollinearScaling

/-
OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Algorithm_6_2_2.lean
Chapter 6, Algorithm 6.2.2. Step 2 uses the upper bound `ᾱ` for the line search and
records the step, new iterate, value, gradient, and positive `ρ_k` satisfying the
discriminant equation. Step 4 gives the formulas for `γ_k`, `y_k`, `C_{k+1}`, and
`δ_{k+1}` with the specified descent and nonvanishing conditions. The algorithm
records explicit sequences on `EuclideanSpace ℝ (Fin n)` and uses `Matrix.PosDef`
for its initial positive-definite matrix.
-/
#check (_root_.BFGS.CollinearScaling.Trajectory :
  ∀ (n : ℕ), (EuclideanSpace ℝ (Fin n) → ℝ) → Type)

#check _root_.BFGS.CollinearScaling.alphaUpperBound
#check _root_.BFGS.CollinearScaling.step
#check _root_.BFGS.CollinearScaling.lineSearchFunction
#check _root_.BFGS.CollinearScaling.lineSearchFunction_apply
#check _root_.BFGS.CollinearScaling.rhoSq
#check _root_.BFGS.CollinearScaling.gamma
#check _root_.BFGS.CollinearScaling.secantVector
#check _root_.BFGS.CollinearScaling.deltaUpdate
#check _root_.collinearScalingBFGSMatrixUpdate

#check _root_.BFGS.CollinearScaling.Trajectory.iterates
#check _root_.BFGS.CollinearScaling.Trajectory.alphaUpperBound
#check _root_.BFGS.CollinearScaling.Trajectory.lineSearchFunction
#check _root_.BFGS.CollinearScaling.Trajectory.alpha_mem_alphaUpperBound
#check _root_.BFGS.CollinearScaling.Trajectory.lineSearchDenom_pos
#check _root_.BFGS.CollinearScaling.Trajectory.lineSearchFunction_apply
#check _root_.BFGS.CollinearScaling.Trajectory.lineSearchFunction_at_alpha
#check _root_.BFGS.CollinearScaling.Trajectory.fVal_succ_eq_lineSearchFunction
#check _root_.BFGS.CollinearScaling.Trajectory.gamma_ne_zero
