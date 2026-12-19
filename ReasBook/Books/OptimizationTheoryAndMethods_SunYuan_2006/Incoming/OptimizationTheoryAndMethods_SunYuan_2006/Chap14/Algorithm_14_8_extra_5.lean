/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_8_extra_1
import ReasLib.Optimization.Algorithms.Newton.Nonsmooth

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/Algorithm_14_8_extra_5.lean
The nonsmooth Newton method uses the matrix generalized Jacobian to select a nonsingular
matrix at each stage. The update in (14.8.18) is x_(k + 1) = x_k - V_k⁻¹(F(x_k)). -/
#check (_root_.NonsmoothNewtonMethod : ℕ → Type)

#check (_root_.NonsmoothNewtonMethod.mk :
  ∀ {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n))
    (V : ℕ → Matrix (Fin n) (Fin n) ℝ),
    (∀ k, V k ∈ generalizedJacobianMatrix F (x k)) →
    (∀ k, IsUnit (V k)) →
    (∀ k, x (k + 1) = nonsmoothNewtonStep F (x k) (V k)) →
    NonsmoothNewtonMethod n)

#check (_root_.nonsmoothNewtonStep :
  ∀ {n : ℕ}, (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) →
    EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n))

#check (_root_.nonsmoothNewtonStep_eq :
  ∀ {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (V : Matrix (Fin n) (Fin n) ℝ),
    nonsmoothNewtonStep F x V = x - Matrix.toEuclideanLin V⁻¹ (F x))

#check (_root_.jacobianMapOfMatrix_eq_toEuclideanCLM :
  ∀ {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ),
    jacobianMapOfMatrix V = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) V)

#check (_root_.jacobianMapOfMatrix_mul :
  ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ),
    jacobianMapOfMatrix (A * B) = jacobianMapOfMatrix A ∘L jacobianMapOfMatrix B)

#check (_root_.jacobianMapOfMatrix_one :
  ∀ {n : ℕ}, jacobianMapOfMatrix (1 : Matrix (Fin n) (Fin n) ℝ) =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))

#check (_root_.NonsmoothNewtonMethod.iterates :
  ∀ {n : ℕ}, NonsmoothNewtonMethod n → ℕ → EuclideanSpace ℝ (Fin n))

#check (_root_.NonsmoothNewtonMethod.iterates_apply :
  ∀ {n : ℕ} (method : NonsmoothNewtonMethod n) (k : ℕ),
    method.iterates k = method.iterate k)

#check (_root_.NonsmoothNewtonMethod.initialPoint :
  ∀ {n : ℕ}, NonsmoothNewtonMethod n → EuclideanSpace ℝ (Fin n))

#check (_root_.NonsmoothNewtonMethod.initialPoint_eq :
  ∀ {n : ℕ} (method : NonsmoothNewtonMethod n), method.initialPoint = method.iterate 0)

#check (_root_.NonsmoothNewtonMethod.selectedOperator :
  ∀ {n : ℕ}, NonsmoothNewtonMethod n → ℕ →
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))

#check (_root_.NonsmoothNewtonMethod.jacobianMatrixOfMap_selectedOperator :
  ∀ {n : ℕ} (method : NonsmoothNewtonMethod n) (k : ℕ),
    jacobianMatrixOfMap (method.selectedOperator k) = method.selectedMatrix k)

#check (_root_.NonsmoothNewtonMethod.selectedMatrix_mem_at :
  ∀ {n : ℕ} (method : NonsmoothNewtonMethod n) (k : ℕ),
    method.selectedMatrix k ∈ generalizedJacobianMatrix method.map (method.iterate k))

#check (_root_.NonsmoothNewtonMethod.exists_selectedJacobianMap :
  ∀ {n : ℕ} (method : NonsmoothNewtonMethod n) (k : ℕ),
    ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      A ∈ generalizedJacobian method.map (method.iterate k) ∧
        jacobianMatrixOfMap A = method.selectedMatrix k)

#check (_root_.NonsmoothNewtonMethod.selectedMatrix_nonsingular_at :
  ∀ {n : ℕ} (method : NonsmoothNewtonMethod n) (k : ℕ), IsUnit (method.selectedMatrix k))

#check (_root_.NonsmoothNewtonMethod.selectedOperator_mem_at :
  ∀ {n : ℕ} (method : NonsmoothNewtonMethod n) (k : ℕ),
    method.selectedOperator k ∈ generalizedJacobian method.map (method.iterate k))

#check (_root_.NonsmoothNewtonMethod.selectedOperator_isInvertible_at :
  ∀ {n : ℕ} (method : NonsmoothNewtonMethod n) (k : ℕ), (method.selectedOperator k).IsInvertible)

#check (_root_.NonsmoothNewtonMethod.selectedOperator_inverse_eq :
  ∀ {n : ℕ} (method : NonsmoothNewtonMethod n) (k : ℕ),
    (method.selectedOperator k).inverse = jacobianMapOfMatrix (method.selectedMatrix k)⁻¹)

#check (_root_.NonsmoothNewtonMethod.iterate_succ_eq :
  ∀ {n : ℕ} (method : NonsmoothNewtonMethod n) (k : ℕ),
    method.iterate (k + 1) = nonsmoothNewtonStep method.map (method.iterate k) (method.selectedMatrix k))
