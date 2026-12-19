/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_3_4

import ReasLib.Analysis.Seminorm.BilinearForm

universe u

open LinearMap
open scoped LinearMap.BilinForm.BInducedNorm

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Proposition_5_0_21.lean
Proposition 5.0.21. A symmetric, diagonally nonnegative, nondegenerate bilinear form is positive
definite. Its primal seminorm is the square root of its diagonal value, and the corresponding dual
norm is the supremum of covector evaluations on the primal unit ball. In finite dimension the
absolute evaluation of a covector on a vector is at most the product of these induced norms.
The dual norm can also be computed using the inverse pairing under `B.toDual`. -/
#check (_root_.LinearMap.BilinForm.abs_apply_le_dualNorm_mul_primalSeminorm :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hB_nonneg : ∀ v : E, 0 ≤ B v v)
    (hB_symm : B.IsSymm) (hB_nondeg : B.Nondegenerate) (g : Module.Dual ℝ E) (x : E),
    let hPos := B.posDef_of_nonneg_of_nondegenerate hB_nonneg hB_symm hB_nondeg
    |g x| ≤ ‖g‖*[B | hPos] * ‖x‖[B | hPos])
