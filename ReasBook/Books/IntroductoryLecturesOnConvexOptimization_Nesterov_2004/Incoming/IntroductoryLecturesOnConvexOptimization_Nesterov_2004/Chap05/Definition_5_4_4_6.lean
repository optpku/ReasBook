/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import ReasLib.Analysis.Matrix.FrobeniusConstraints

open Matrix
open scoped RealSymmetricMatrixSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_4_6.lean
Definition 5.4.4.6. For symmetric matrices `A₁, …, Aₘ ∈ 𝕊ⁿ` and `b ∈ ℝᵐ`, the associated
affine subspace is cut out by `⟨Aᵢ, X⟩_F = bᵢ` for all `i`. It is the affine preimage
of the singleton `{b}` under the linear map of Frobenius constraint values. -/
#check (_root_.realSymmetricMatrixAssociatedAffineSubspace :
  ∀ {m n : ℕ}, (Fin m → 𝕊^n) → EuclideanSpace ℝ (Fin m) → AffineSubspace ℝ (𝕊^n))

#check (_root_.realSymmetricMatrixConstraintMap :
  ∀ {m n : ℕ}, (Fin m → 𝕊^n) → 𝕊^n →ₗ[ℝ] EuclideanSpace ℝ (Fin m))

#check (_root_.realSymmetricMatrixConstraintMap_apply :
  ∀ {m n : ℕ} (A : Fin m → 𝕊^n) (X : 𝕊^n) (i : Fin m),
    realSymmetricMatrixConstraintMap A X i = ⟪A i, X⟫_F)

#check (_root_.mem_realSymmetricMatrixAssociatedAffineSubspace_iff :
  ∀ {m n : ℕ} {A : Fin m → 𝕊^n} {b : EuclideanSpace ℝ (Fin m)} {X : 𝕊^n},
    X ∈ realSymmetricMatrixAssociatedAffineSubspace A b ↔
      ∀ i : Fin m, ⟪A i, X⟫_F = b i)
