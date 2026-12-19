/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import ReasLib.Optimization.Broyden.LeastChange

open scoped Matrix.Norms.Frobenius

-- The Hessian least-change predicate specializes to the Frobenius norm (Chapter 1).
-- The rank-one update formula is the one used in Definition 5.1-extra-4.

section

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/- Vectorization reads the entries at row-column pairs and preserves their Frobenius norm. -/
#check (_root_.Matrix.frobeniusEuclidean_apply :
  ∀ (A : Matrix (Fin n) (Fin n) ℝ) (ij : Fin n × Fin n),
    (Matrix.frobeniusEuclidean A) ij = A ij.1 ij.2)
#check (((Matrix.frobeniusEuclidean (m := Fin n) (n := Fin n)).norm_map A).symm :
  ‖A‖ = ‖Matrix.frobeniusEuclidean A‖)

end

#check (_root_.Broyden.rankOneUpdate_isLeastChange :
  ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n)), s ≠ 0 →
    QuasiNewton.IsLeastChangeHessianUpdate (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ‖A‖)
      B (broydenRankOneUpdate B s y) s y)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Theorem_5_1_9.lean
Theorem 5.1.9: for `B : Matrix (Fin n) (Fin n) ℝ` and `s y : Fin n → ℝ` with
`s ≠ 0`, a matrix `Bhat` equals the Broyden rank-one update
`B + (dotProduct s s)⁻¹ • Matrix.vecMulVec (y - B.mulVec s) s` if and only if `Bhat` is a
solution of the constrained minimization problem `min {‖C - B‖ : C.mulVec s = y}` in the
Frobenius norm. In particular, this update is the unique Frobenius-nearest matrix satisfying the
quasi-Newton equation `Bhat.mulVec s = y`.
-/
#check (_root_.Broyden.eq_rankOneUpdate_iff_isLeastChange :
  ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s y : EuclideanSpace ℝ (Fin n))
    (Bhat : Matrix (Fin n) (Fin n) ℝ), s ≠ 0 →
      (Bhat = broydenRankOneUpdate B s y ↔
        QuasiNewton.IsLeastChangeHessianUpdate
          (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ‖A‖) B Bhat s y))
