/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Matrix.PosDef

open Matrix
open scoped ComplexOrder

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_8_3.lean
Definition 1.8.3 equips real coordinate vectors with the norm and inner product
induced by a positive definite matrix. The normed group uses positive definiteness,
while the inner product construction only requires positive semidefiniteness.
`Matrix.PosDef.posSemidef` supplies that hypothesis for a positive definite matrix.
-/
#check (_root_.Matrix.toNormedAddCommGroup :
  ∀ {ι : Type*} {𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (M : Matrix ι ι 𝕜),
    M.PosDef → NormedAddCommGroup (ι → 𝕜))

#check (_root_.Matrix.toInnerProductSpace :
  ∀ {ι : Type*} {𝕜 : Type*} [Fintype ι] [RCLike 𝕜] (M : Matrix ι ι 𝕜)
    (hM : M.PosSemidef), @InnerProductSpace 𝕜 (ι → 𝕜) _ (M.toSeminormedAddCommGroup hM))

namespace MatrixPosDef

scoped notation:70 "⟪" x ", " y "⟫_[" A:arg "]" => Matrix.PosDef.weightedInner A x y
scoped notation:max "‖" x "‖[" A:arg "]" => Matrix.PosDef.weightedNorm A x

end MatrixPosDef

open scoped MatrixPosDef

/- The matrix subtype selects the weighted geometry on `Fin n → ℝ`. The scoped
notation expresses the induced operations, whose coordinate formulas use
`Matrix.dotProduct_mulVec` to identify the textbook pairings and quadratic forms. -/
#check (_root_.Matrix.PosDef.WeightedSpace :
  ∀ {n : ℕ}, {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} → Type)

#check (_root_.Matrix.PosDef.instNormedAddCommGroupWeightedSpace :
  ∀ {n : ℕ} (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}),
    NormedAddCommGroup (Matrix.PosDef.WeightedSpace A))

#check (_root_.Matrix.PosDef.instInnerProductSpaceWeightedSpace :
  ∀ {n : ℕ} (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}),
    @InnerProductSpace ℝ (Matrix.PosDef.WeightedSpace A) _
      (Matrix.toNormedAddCommGroup A.1 A.2).toSeminormedAddCommGroup)

#check (_root_.Matrix.PosDef.instCompleteSpaceWeightedSpace :
  ∀ {n : ℕ} (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}),
    CompleteSpace (Matrix.PosDef.WeightedSpace A))

#check (_root_.Matrix.PosDef.weightedInner :
  ∀ {n : ℕ}, {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)

#check (_root_.Matrix.PosDef.weightedNorm :
  ∀ {n : ℕ}, {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} → (Fin n → ℝ) → ℝ)

#check (_root_.Matrix.PosDef.inner_eq_dotProduct_mulVec :
  ∀ {n : ℕ} (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (x y : Fin n → ℝ),
    ⟪x, y⟫_[A] = dotProduct (A.1 *ᵥ x) y)

#check (_root_.Matrix.PosDef.norm_eq_sqrt_mulVec_dotProduct :
  ∀ {n : ℕ} (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (x : Fin n → ℝ),
    ‖x‖[A] = Real.sqrt (dotProduct (A.1 *ᵥ x) x))

#check (_root_.Matrix.PosDef.norm_coordEquiv_eq_sqrt_inner_toEuclideanLin :
  ∀ {n : ℕ} (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (x : EuclideanSpace ℝ (Fin n)),
    ‖EuclideanSpace.equiv (Fin n) ℝ x‖[A] = Real.sqrt (inner ℝ (A.1.toEuclideanLin x) x))

#check (_root_.Matrix.PosDef.one_norm_coordEquiv_eq :
  ∀ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)),
    ‖EuclideanSpace.equiv (Fin n) ℝ x‖[⟨(1 : Matrix (Fin n) (Fin n) ℝ), Matrix.PosDef.one⟩] = ‖x‖)
