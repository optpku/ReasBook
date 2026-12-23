/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_3
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1
import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Optimization.QuasiNewton.InverseUpdateLaws

noncomputable section

open Matrix

/-
Domain sampling for this item:
- primary domain: quasi-Newton matrix updates on real Euclidean spaces;
- sampled owner declarations in this domain:
  `dfpInverseUpdate`,
  `bfgsHessianUpdate`,
  `bfgsInverseUpdate`,
  `dfpDualHessianUpdate`,
  `satisfiesQuasiNewtonEquation`,
  `right_ne_zero_of_dotProduct_ne_zero`,
  `posDef_dotProduct_mulVec_ne_zero`,
  `Matrix.PosDef`;
- best owner abstraction: the Chapter 5 update owners together with the operator-valued secant
  equation from `Definition_5_1_extra_1`, while the denominator helpers are already owned by
  `Definition_5_2_extra_1`;
- primitive data here: a current matrix and secant pair `s y`;
- derived API here: quasi-Newton, symmetry, positive-definiteness, and source-facing exchange
  recalls for the canonical update owners, reusing the established denominator lemmas instead of
  restating them.

This file therefore reuses the Chapter 5 owners directly instead of keeping parallel local
matrix-update definitions.
-/

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

#check @_root_.dfpInverseUpdate_satisfiesQuasiNewtonEquation

#check @_root_.dfpInverseUpdate_isSymm

#check @_root_.dfpInverseUpdate_posDef_of_posDef_of_curvature

#check @_root_.bfgsInverseUpdate_satisfiesQuasiNewtonEquation

#check @_root_.bfgsInverseUpdate_isSymm

#check @_root_.bfgsInverseUpdate_posDef_of_posDef_of_curvature

/- Chapter05 Exercise 5.3 (7): after exchanging the inverse and Hessian roles and swapping the
secant data `(s, y) ↦ (y, s)`, the DFP matrix formula is exactly the canonical owner
`bfgsHessianUpdate`. -/
#check bfgsHessianUpdate

/- Chapter05 Exercise 5.3 (8): after exchanging the inverse and Hessian roles and swapping the
secant data `(s, y) ↦ (y, s)`, the inverse-Hessian BFGS formula is exactly the existing owner
theorem `dfpDualHessianUpdate_eq_bfgsInverseUpdate`. -/
#check dfpDualHessianUpdate_eq_bfgsInverseUpdate

end
