/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_8_3
import ReasLib.Analysis.Matrix.PosDef

open Matrix
open scoped MatrixPosDef

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Lemma_1_8_5.lean
Lemma 1.8.5 states that the weighted norm induced by a positive definite real matrix
is equivalent to the identity-induced norm on real coordinate vectors.
The proof factors the matrix as `Bᵀ B` and uses the Euclidean norm bounds for `B`
after transport by `EuclideanSpace.equiv`.
-/
#check (_root_.Matrix.PosDef.exists_weightedNorm_bounds :
  ∀ {n : ℕ} (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}),
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ x : Fin n → ℝ,
        c₁ * ‖x‖[⟨(1 : Matrix (Fin n) (Fin n) ℝ), PosDef.one⟩] ≤ ‖x‖[A] ∧
        ‖x‖[A] ≤ c₂ * ‖x‖[⟨(1 : Matrix (Fin n) (Fin n) ℝ), PosDef.one⟩])

/- Transporting the weighted norm through `EuclideanSpace.equiv` rewrites the comparison
as the textbook bound `c₁ ‖x‖ ≤ √⟪Ax, x⟫ ≤ c₂ ‖x‖`. -/
#check (_root_.Matrix.PosDef.exists_sqrt_inner_bounds :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef),
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ x : EuclideanSpace ℝ (Fin n),
        c₁ * ‖x‖ ≤ Real.sqrt (inner ℝ (A.toEuclideanLin x) x) ∧
          Real.sqrt (inner ℝ (A.toEuclideanLin x) x) ≤ c₂ * ‖x‖)

/- Squaring the two bounds shows that the weighted quadratic form `⟪Ax, x⟫` of a
positive definite real matrix is bounded above and below by positive multiples of the
squared Euclidean norm. -/
#check (_root_.posDef_exists_quadraticForm_bounds :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef),
    ∃ m > 0, ∃ M > 0,
      ∀ x : EuclideanSpace ℝ (Fin n),
        m * ‖x‖ ^ 2 ≤ inner ℝ (A.toEuclideanLin x) x ∧
          inner ℝ (A.toEuclideanLin x) x ≤ M * ‖x‖ ^ 2)
