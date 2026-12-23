/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_4_3

namespace SunYuan.OriginalNorm

/-- At the vector (1,1) the Euclidean and function norms have different squares. -/
theorem not_leastSquaresOwnerResidual_normSq_eq_surfaceResidual_normSq :
    ¬ ∀ (J : Matrix (Fin 2) (Fin 1) ℝ) (rk : EuclideanSpace ℝ (Fin 2))
        (s : EuclideanSpace ℝ (Fin 1)),
      ‖Matrix.toEuclideanLin J s + rk‖ ^ 2 = ‖J.mulVec s.ofLp + rk.ofLp‖ ^ 2 := by
  intro h
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ => 1)
  have he := h 0 v 0
  have hv : ‖v.ofLp‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp [v]
  have h2 : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [v]
  simp only [map_zero, zero_add, Matrix.zero_mulVec] at he
  nlinarith [norm_nonneg v.ofLp]

end SunYuan.OriginalNorm
