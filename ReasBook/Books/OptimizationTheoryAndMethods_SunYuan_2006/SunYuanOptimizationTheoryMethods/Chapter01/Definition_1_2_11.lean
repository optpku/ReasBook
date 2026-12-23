/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.LinearAlgebra.Matrix.Block
import ReasLib.LinearAlgebra.Matrix.Reducibility

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [Zero R]

-- `Mathlib.LinearAlgebra.Matrix.Irreducible.Defs` already owns `Matrix.IsIrreducible`
-- for the nonnegative-matrix notion, so this file keeps the source's unrestricted
-- subset-witness notion under distinct names. Specializing to `Matrix (Fin n) (Fin n) ℝ`
-- recovers the textbook real-matrix definition.

#check @_root_.Matrix.IsSubsetReducible

#check @_root_.Matrix.instDecidableIsSubsetReducible

#check @_root_.Matrix.IsSubsetIrreducible

/- The source reducibility predicate is equivalent to the subset-witness formulation. -/
omit [DecidableEq ι] in
#check @_root_.Matrix.isSubsetReducible_iff

#check @_root_.Matrix.isSubsetReducible_iff_exists_blockTriangularForm

/- The source irreducible predicate is the negation of `Matrix.IsSubsetReducible`. -/
omit [DecidableEq ι] in
#check @_root_.Matrix.isSubsetIrreducible_iff_not_isSubsetReducible

end Matrix
