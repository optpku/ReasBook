/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.LinearAlgebra.Matrix.Cholesky

open Matrix

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Algorithm_5_0_2.lean
Algorithm 5.0.2. Given an invertible Cholesky factorization `A = L * Lᵀ`, first compute
`y = ⅟L *ᵥ b`, then `x = ⅟(Lᵀ) *ᵥ y`. This gives `A *ᵥ x = b`.
Positive definiteness and triangularity concern the existence and form of a Cholesky
factorization. The solve identity follows from the supplied factorization and invertibility
of `L`. -/
#check (_root_.Matrix.mulVec_cholesky_solve :
  ∀ {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A L : Matrix ι ι R) (b : ι → R) (_hfactor : A = L * Lᵀ) (hL : Invertible L),
    A *ᵥ ((@Matrix.invertibleTranspose _ _ _ _ _ L hL).invOf *ᵥ (hL.invOf *ᵥ b)) = b)
