/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.LinearAlgebra.Matrix.ModifiedCholesky

/-! # Sun–Yuan, Algorithm 3.3.2. Modified Cholesky factorization -/

#check @_root_.modifiedCholeskySystemMatrix
#check @_root_.ModifiedCholeskyFactorization
#check @_root_.ModifiedCholeskyFactorization.tailIndices
#check @_root_.ModifiedCholeskyFactorization.strictTailIndices
#check @_root_.ModifiedCholeskyFactorization.pivotIndex
#check @_root_.ModifiedCholeskyFactorization.gamma
#check @_root_.ModifiedCholeskyFactorization.xi
#check @_root_.ModifiedCholeskyFactorization.beta
#check @_root_.ModifiedCholeskyFactorization.γ
#check @_root_.ModifiedCholeskyFactorization.ξ
#check @_root_.ModifiedCholeskyFactorization.β
#check @_root_.ModifiedCholeskyFactorization.CAt
#check @_root_.ModifiedCholeskyFactorization.LAt
#check @_root_.ModifiedCholeskyFactorization.dAt
#check @_root_.ModifiedCholeskyFactorization.eAt
#check @_root_.ModifiedCholeskyFactorization.thetaAt
#check @_root_.ModifiedCholeskyFactorization.permAt
#check @_root_.ModifiedCholeskyFactorization.pivotAt
#check @_root_.ModifiedCholeskyFactorization.C
#check @_root_.ModifiedCholeskyFactorization.L
#check @_root_.ModifiedCholeskyFactorization.d
#check @_root_.ModifiedCholeskyFactorization.e
#check @_root_.ModifiedCholeskyFactorization.theta
#check @_root_.ModifiedCholeskyFactorization.perm
#check @_root_.ModifiedCholeskyFactorization.pivot
#check @_root_.ModifiedCholeskyFactorization.correctionMatrix
#check @_root_.ModifiedCholeskyFactorization.correctedMatrix
#check @_root_.ModifiedCholeskyFactorization.permutedCorrectedMatrix
#check @_root_.ModifiedCholeskyFactorization.shiftUpperBound1
#check @_root_.ModifiedCholeskyFactorization.shiftUpperBound2
#check @_root_.ModifiedCholeskyFactorization.pivotAt_step_eq
#check @_root_.ModifiedCholeskyFactorization.permAt_step_eq
#check @_root_.ModifiedCholeskyFactorization.thetaAt_step_eq
#check @_root_.ModifiedCholeskyFactorization.dAt_step_eq
#check @_root_.ModifiedCholeskyFactorization.eAt_step_eq
#check @_root_.ModifiedCholeskyFactorization.d_pos
#check @_root_.ModifiedCholeskyFactorization.correction_nonneg
#check @_root_.ModifiedCholeskyFactorization.factorization
