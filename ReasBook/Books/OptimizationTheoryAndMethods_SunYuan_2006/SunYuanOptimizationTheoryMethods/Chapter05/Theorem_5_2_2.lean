/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1
import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Optimization.Broyden.PositiveDefinite

noncomputable section

open Matrix

/-
Domain sampling for this file:
- primary domain: positive-definite inverse-Hessian Broyden-class updates on the Chapter 5
  Euclidean-space matrix model;
- sampled project owners in this domain:
  `broydenClassInverseUpdate`,
  `broydenClassInverseUpdate_mulVec`,
  `right_ne_zero_of_dotProduct_ne_zero`,
  `posDef_dotProduct_mulVec_ne_zero`,
  `Matrix.PosDef.dotProduct_mulVec_pos`;
- best owner abstraction: the Chapter 5 inverse-form Broyden-class owner
  `broydenClassInverseUpdate`;
- primitive data here: a positive-definite current matrix `H`, secant data `s y`, and the
  Broyden parameter `φ`;
- derived API here: only the positive-definiteness criterion in Theorem 5.2.2, expressed as a
  bridge theorem over the existing update owner and the denominator lemmas now exposed by that
  same Chapter 5 owner file.

This file therefore reuses the established Chapter 5 Broyden update and curvature/nonvanishing
API directly instead of keeping a second local denominator lemma.
-/

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

#check @_root_.broydenClassDirectionOuter_posSemidef

#check @_root_.broydenClassInverseUpdate_posDef_of_nonnegativeParameter

#check @_root_.broydenClassInverseUpdate_posDef_iff

end
