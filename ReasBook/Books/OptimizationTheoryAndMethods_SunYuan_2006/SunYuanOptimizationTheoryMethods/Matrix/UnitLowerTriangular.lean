/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.LinearAlgebra.Matrix.Block
import ReasLib.LinearAlgebra.Matrix.UnitLowerTriangular
import Mathlib.Tactic.Recall

namespace Matrix

variable {n R : Type*} [Preorder n] [Zero R] [One R]

#check @_root_.Matrix.IsUnitLowerTriangular

#check @_root_.Matrix.IsUnitLowerTriangular.blockTriangular_toDual
example {M : Matrix n n R}
    (hM : M.IsUnitLowerTriangular) :
    M.BlockTriangular OrderDual.toDual := by
  apply _root_.Matrix.IsUnitLowerTriangular.blockTriangular_toDual <;> assumption

#check @_root_.Matrix.IsUnitLowerTriangular.diag_eq_one
example {M : Matrix n n R}
    (hM : M.IsUnitLowerTriangular) :
    M.diag = 1 := by
  apply _root_.Matrix.IsUnitLowerTriangular.diag_eq_one <;> assumption

#check @_root_.Matrix.IsUnitLowerTriangular.apply_eq_zero
example {M : Matrix n n R}
    (hM : M.IsUnitLowerTriangular) {i j : n} (hij : i < j) :
    M i j = 0 := by
  apply _root_.Matrix.IsUnitLowerTriangular.apply_eq_zero <;> assumption

#check @_root_.Matrix.IsUnitLowerTriangular.apply_diag
example {M : Matrix n n R}
    (hM : M.IsUnitLowerTriangular) (i : n) :
    M i i = 1 := by
  apply _root_.Matrix.IsUnitLowerTriangular.apply_diag <;> assumption

end Matrix
