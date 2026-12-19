/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_4
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import ReasLib.Optimization.Broyden.CorrectionDirection

open Matrix

noncomputable section

section

variable {n : ℕ}

-- Local declaration justification (source-local notation): this item-owned helper file keeps the
-- fixed Euclidean-space notation from the surrounding source formulas local to the item API.
local notation "Point" => EuclideanSpace ℝ (Fin n)
-- Local declaration justification (source-local notation): this helper file works on one fixed
-- real square-matrix space, and the alias is local shorthand rather than reusable notation.
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

#check @_root_.broydenClassDirection

#check @_root_.broydenClassDirection_eq

#check @_root_.bfgsInverseUpdate_eq_dfpInverseUpdate_add_broydenClassDirection

end
