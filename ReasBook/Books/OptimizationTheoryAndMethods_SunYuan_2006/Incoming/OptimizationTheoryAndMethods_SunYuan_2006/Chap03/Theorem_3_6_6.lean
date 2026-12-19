/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6.ExactNewton
import Mathlib.Tactic.Recall

/-! # Inexact Newton convergence, Theorem 3.6.6 (pp. 169–170)

The first and third textbook assertions need additional hypotheses.
The second assertion holds with the upper bound on the forcing terms as stated.
-/

open Filter Topology Asymptotics

variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)

-- S-014-L61. The residual contraction is valid for arbitrary η < 1.
-- A Euclidean contraction requires control of the norm comparison constant.
recall _root_.inexactNewton_converges_linearly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (xStar : E) (η t : ℝ)
    (h_regular : IsRegularZero F xStar)
    (hη_nonneg : 0 ≤ η)
    (hη_lt_t : η < t)
    (ht_lt_one : t < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → E, ∀ ηSeq : ℕ → ℝ,
      ‖x 0 - xStar‖ ≤ ε →
      IsInexactNewtonSequence F x s r ηSeq →
      (∀ k : ℕ, ηSeq k ≤ η) →
      InexactNewtonLinearConvergence F xStar t x
#check @_root_.inexactNewton_tendsto_root_and_eventually_linear_of_forcing_bounded
#check @_root_.exists_regularZero_not_eventuallyLinear_inexactNewton

/-- S-014-L75. The original version omits 0 ≤ η. With a negative upper bound
there is no admissible forcing sequence, so any positive radius works. -/
theorem SunYuan.inexactNewton_superlinear_of_forcing_tendsto_zero
    (F : Point → Point) (xStar : Point) (η : ℝ)
    (h_regular : IsRegularZero F xStar)
    (hη_lt_one : η < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → Point, ∀ ηSeq : ℕ → ℝ,
      ‖x 0 - xStar‖ < ε →
      IsInexactNewtonSequence F x s r ηSeq →
      HasInexactNewtonForcingBound ηSeq η →
      Tendsto ηSeq atTop (nhds 0) →
      HasSuperlinearConvergenceTo x xStar := by
  by_cases hη : 0 ≤ η
  · exact inexactNewton_tendsto_root_and_superlinear_of_forcing_tendsto_zero
      F xStar η h_regular hη hη_lt_one
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x s r ηSeq _ _ hbound
    exact (hη ((hbound.1 0).trans (hbound.2 0))).elim

-- S-014-L89. The proof uses a quadratic Taylor remainder at (3.6.30).
recall _root_.inexactNewton_tendsto_root_and_quadratic_of_forcing_isBigO {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (h_regular : IsRegularZero F xStar)
    (h_lipschitz :
      ∃ r > 0, ∃ γ : NNReal,
        LipschitzOnWith γ (fderiv ℝ F) (Metric.ball xStar r))
    (hη_nonneg : 0 ≤ η)
    (hη_lt_one : η < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → EuclideanSpace ℝ (Fin n), ∀ ηSeq : ℕ → ℝ,
      ‖x 0 - xStar‖ < ε →
      IsInexactNewtonSequence F x s r ηSeq →
      HasInexactNewtonForcingBound ηSeq η →
      (ηSeq =O[atTop] fun k ↦ ‖F (x k)‖) →
      HasQuadraticConvergenceTo x xStar
#check @_root_.SunYuan.NewtonThreeHalves.exists_regularZero_not_quadratic
