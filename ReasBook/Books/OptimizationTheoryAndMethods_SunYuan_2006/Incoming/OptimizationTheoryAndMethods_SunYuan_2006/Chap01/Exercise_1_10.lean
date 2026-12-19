/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Analysis.Calculus.Taylor

-- The centered form is `ReasLib.abs_quadraticTaylorError_le_of_hessian_basepoint`
-- in `ReasLib.Analysis.Calculus.Taylor`.

/-
Chapter01 Exercise 1.10

Recall-only entry: this exercise asks for Theorem 1.2.23, whose owner declaration is
`ReasLib.abs_quadraticTaylorError_le_of_hessian_lipschitzOn`.
-/
#check ReasLib.abs_quadraticTaylorError_le_of_hessian_lipschitzOn
