/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1
import ReasLib.Optimization.Broyden.SelfScalingExpansion

noncomputable section

-- Domain sampling:
-- * primary domain: Chapter 5 inverse-form quasi-Newton / self-scaling variable-metric updates.
-- * sampled same-domain Chapter 5 owners: `dfpInverseUpdate`, `broydenClassDirection`, and
--   `broydenClassInverseUpdate`.
-- * core/canonical owners kept here: `ssvmCorrectionVector` and `ssvmInverseUpdate`.
-- * bridge/view layer kept here: the textbook square-root direction is reused through the
--   existing Chapter 5 owner `broydenClassDirection`, rather than introducing a second SSVM
--   direction owner.

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

#check @_root_.ssvmCorrectionVector

#check @_root_.ssvmCorrectionVector_eq

#check @_root_.ssvmInverseUpdate

#check @_root_.ssvmInverseUpdate_eq_dfpInverseUpdate_add

#check @_root_.ssvmInverseUpdate_eq

#check @_root_.broydenClassDirection_eq_sqrt_smul_ssvmCorrectionVector

#check @_root_.ssvmInverseUpdate_eq_broydenClassDirection

#check @_root_.ssvmInverseUpdate_one_eq_broydenClassDirection

end
