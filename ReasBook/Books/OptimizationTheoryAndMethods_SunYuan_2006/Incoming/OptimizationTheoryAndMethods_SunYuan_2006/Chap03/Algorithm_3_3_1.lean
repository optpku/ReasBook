/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_3_2
import ReasLib.Optimization.Algorithms.Newton.Modified

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Algorithm_3_3_1.lean
Algorithm 3.3.1 specifies the modified Newton iteration using the Gill–Murray
modified Cholesky factorization of Algorithm 3.3.2 and exact line search on the
nonnegative ray. The Hessian matrix, safeguard parameter, diagonal correction,
corrected Hessian, and safeguard bounds are views of the stage factorization.
-/
#check (_root_.Newton.ModifiedRun : (n : ℕ) → (EuclideanSpace ℝ (Fin n) → ℝ) → Type)
