/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Analysis.Normed.VectorNorm
import ReasLib.Analysis.Matrix.PosDef
import ReasLib.Analysis.Normed.Lp.CoordinateNorm

open Matrix
open scoped BigOperators

-- Analogues checked for this item: `Seminorm`, `NormedSpace.Core`,
-- `PiLp.norm_seminormedAddCommGroupToPi`, `PiLp.norm_eq_of_nat`, `lp.norm_eq_ciSup`,
-- `Finset.sup'`, `Matrix.PosDef`.

variable {n : ℕ}

#check @_root_.IsVectorNorm

#check @_root_.isVectorNorm_iff

namespace IsVectorNorm

variable {f : (Fin n → ℝ) → ℝ}

#check @_root_.IsVectorNorm.map_zero

#check @_root_.IsVectorNorm.map_neg

#check @_root_.IsVectorNorm.toSeminorm

#check @_root_.IsVectorNorm.toSeminorm_apply

#check @_root_.IsVectorNorm.toSeminorm_eq_zero_iff

#check @_root_.IsVectorNorm.toAddGroupNorm

#check @_root_.IsVectorNorm.toAddGroupNorm_apply

end IsVectorNorm

#check @_root_.lpNorm

#check @_root_.lpNorm_eq_sum

#check @_root_.lpNorm_isVectorNorm

#check @_root_.linftyNorm

#check @_root_.l1Norm

#check @_root_.l2Norm

notation3:max "‖" x "‖∞" => linftyNorm x
notation3:max "‖" x "‖₁" => l1Norm x
notation3:max "‖" x "‖₂" => l2Norm x

#check @_root_.linftyNorm_eq_finset_sup'_abs

#check @_root_.linftyNorm_eq_iSup_abs

#check @_root_.linftyNorm_isVectorNorm

#check @_root_.l1Norm_eq_sum_abs

#check @_root_.l1Norm_isVectorNorm

#check @_root_.l2Norm_eq_sqrt_sum_sq

#check @_root_.l2Norm_isVectorNorm

#check @_root_.ellipsoidNorm

#check @_root_.ellipsoidNorm_eq_sqrt_dotProduct_mulVec

#check @_root_.ellipsoidNorm_isVectorNorm
