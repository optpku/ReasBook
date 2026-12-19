/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Asymptotics.Lemmas
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_6_extra_2
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6.ForcingBound

open Filter Asymptotics

section InexactNewtonMethod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the forcing sequence is `O(‖F (x k)‖)`, then the residuals are `O(‖F (x k)‖²)`. -/
theorem IsInexactNewtonSequence.residual_isBigO_of_function_sq_of_forcing_isBigO
    {F : E → E} {x s r : ℕ → E} {ηSeq : ℕ → ℝ} {η : ℝ}
    (h_inexact : IsInexactNewtonSequence F x s r ηSeq)
    (hη_bound : HasInexactNewtonForcingBound ηSeq η)
    (hηBigO : ((fun k ↦ ηSeq k) =O[atTop] fun k ↦ ‖F (x k)‖)) :
    ((fun k ↦ ‖r k‖) =O[atTop] fun k ↦ ‖F (x k)‖ ^ (2 : ℕ)) := by
  have h_forcing_mul_isBigO :
      (fun k ↦ ηSeq k * ‖F (x k)‖) =O[atTop] fun k ↦ ‖F (x k)‖ ^ (2 : ℕ) := by
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
      hηBigO.mul (isBigO_refl (fun k ↦ ‖F (x k)‖) atTop)
  exact (h_inexact.residual_isBigO hη_bound.nonneg).trans h_forcing_mul_isBigO

end InexactNewtonMethod
