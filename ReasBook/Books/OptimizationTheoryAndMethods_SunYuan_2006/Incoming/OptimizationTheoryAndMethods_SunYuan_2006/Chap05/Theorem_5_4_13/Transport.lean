/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.FDeriv.Matrix

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Theorem_5_4_13/Transport.lean
The matrix corresponding to `fderiv ℝ F x` under the Euclidean-space/matrix equivalence. -/
#check (_root_.EuclideanSpace.fderivMatrix :
  ∀ {n : ℕ}, (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) →
    EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)

section

variable (n : ℕ)

/- `BroydenPoint` is the ambient Euclidean space `ℝ^n` for Broyden rank-one transport. -/
#check (EuclideanSpace ℝ (Fin n) : Type)

/- `BroydenOperator` is the type of continuous linear endomorphisms of that space. -/
#check ((EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : Type)

/- `BroydenMatrix` is the type of square real matrices representing Jacobian approximations. -/
#check (Matrix (Fin n) (Fin n) ℝ : Type)

/- `matrixToOperator` transports a Jacobian approximation to its Euclidean linear map. -/
#check (⇑(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) :
  Matrix (Fin n) (Fin n) ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))

/- `operatorToMatrix` transports a Euclidean linear map to its matrix in the standard basis. -/
#check (⇑(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm :
  (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → Matrix (Fin n) (Fin n) ℝ)

/- `operatorToMatrix_matrixToOperator` is the matrix-side round trip. -/
#check (StarAlgEquiv.symm_apply_apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) :
  ∀ B : Matrix (Fin n) (Fin n) ℝ,
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) B) = B)

/- `matrixToOperator_operatorToMatrix` is the operator-side round trip. -/
#check (StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) :
  ∀ B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm B) = B)

end
