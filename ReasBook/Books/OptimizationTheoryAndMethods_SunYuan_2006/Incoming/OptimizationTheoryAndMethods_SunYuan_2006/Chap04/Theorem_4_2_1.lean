/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_2_1
import Mathlib.Tactic.Recall

open Matrix
noncomputable section
section
variable {n : ℕ}
local notation "Point" => ConjugateGradientPoint n
namespace LinearConjugateGradientMethod
variable {G : Matrix (Fin n) (Fin n) ℝ} {b : (ConjugateGradientPoint n)}

-- S-019-L124
#check @_root_.LinearConjugateGradientMethod.residual_eq
example (A : LinearConjugateGradientMethod G b) {k : ℕ} (hk : A.g k ≠ 0) :
    A.g (k + 1) = A.g k + A.α k • Matrix.toEuclideanLin G (A.d k) := by
  apply _root_.LinearConjugateGradientMethod.residual_eq <;> assumption

end LinearConjugateGradientMethod
end
end

open Matrix
noncomputable section
section
variable {n : ℕ}
local notation "Point" => ConjugateGradientPoint n

-- S-019-L200
#check @_root_.posDefDistinctEigenvalueCount_le
example {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    posDefDistinctEigenvalueCount hG ≤ n := by
  apply _root_.posDefDistinctEigenvalueCount_le <;> assumption

-- S-019-L209
#check @_root_.linearConjugateGradient_terminatesBy_distinctEigenvalueCount
example (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (b : Point)
    (A : LinearConjugateGradientMethod G b) :
    ∃ k : ℕ, k ≤ posDefDistinctEigenvalueCount hG ∧ A.IsFirstTerminatingIndex k := by
  apply _root_.linearConjugateGradient_terminatesBy_distinctEigenvalueCount <;> assumption

-- S-019-L222
theorem linearConjugateGradient_direction_conjugate (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (b : Point)
    (A : LinearConjugateGradientMethod G b) {i j : ℕ}
    (_hi : i ≤ posDefDistinctEigenvalueCount hG) (hj : j < i) :
    dotProduct (A.d i) (Matrix.toEuclideanLin G (A.d j)) = 0 := by
  exact A.direction_conjugate hG hj

-- S-019-L230
theorem linearConjugateGradient_residual_orthogonal (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (b : Point)
    (A : LinearConjugateGradientMethod G b) {i j : ℕ}
    (_hi : i ≤ posDefDistinctEigenvalueCount hG) (hj : j < i) :
    dotProduct (A.g i) (A.g j) = 0 := by
  exact A.residual_orthogonal hG hj

-- S-019-L238
theorem linearConjugateGradient_direction_dot_residual (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (b : Point)
    (A : LinearConjugateGradientMethod G b) {i : ℕ}
    (_hi : i ≤ posDefDistinctEigenvalueCount hG) :
    dotProduct (A.d i) (A.g i) = -dotProduct (A.g i) (A.g i) := by
  exact A.direction_dot_residual hG i

-- S-019-L246
theorem linearConjugateGradient_residualSubspace_eq_krylovSubspace (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (b : Point)
    (A : LinearConjugateGradientMethod G b) {i : ℕ}
    (_hi : i ≤ posDefDistinctEigenvalueCount hG) :
    A.residualSubspace i = conjugateGradientKrylovSubspace G (A.g 0) i := by
  exact A.residualSubspace_eq_krylovSubspace i

-- S-019-L254
theorem linearConjugateGradient_directionSubspace_eq_krylovSubspace (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (b : Point)
    (A : LinearConjugateGradientMethod G b) {i : ℕ}
    (_hi : i ≤ posDefDistinctEigenvalueCount hG) :
    A.directionSubspace i = conjugateGradientKrylovSubspace G (A.g 0) i := by
  exact A.directionSubspace_eq_krylovSubspace i

end
end
