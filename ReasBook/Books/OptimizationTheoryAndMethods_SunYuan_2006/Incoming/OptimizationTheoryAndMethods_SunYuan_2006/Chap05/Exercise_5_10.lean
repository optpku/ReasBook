/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Optimization.LBFGS
import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_7_2
import ReasLib.Optimization.LBFGS.Run

noncomputable section

universe u

/-!
Chapter05 Exercise 5.10

This exercise asks for a MATLAB or FORTRAN implementation of the L-BFGS algorithm from `§5.9`.
The checks below reference the shared APIs for stored correction pairs (`LBFGS.CorrectionPair`),
the two-loop recursion (`LBFGS.twoLoop`), and Euclidean L-BFGS runs (`LBFGSMethod`).
-/

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Exercise_5_10.lean
Chapter05 Exercise 5.10 checks the canonical L-BFGS implementation APIs.
-/
#check (_root_.LBFGS.CorrectionPair : Type u → Type u)

#check (@_root_.LBFGS.twoLoop :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (E →ₗ[ℝ] E) → E → List (LBFGS.CorrectionPair E) → E)

#check (_root_.LBFGSMethod : (n : ℕ) → (EuclideanSpace ℝ (Fin n) → ℝ) → Type)
