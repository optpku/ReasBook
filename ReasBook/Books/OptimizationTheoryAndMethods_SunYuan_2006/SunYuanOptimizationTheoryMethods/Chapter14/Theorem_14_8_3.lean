/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_8_3.Neighborhood
import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_8_3.Rate

noncomputable section

open scoped GeneralizedJacobian

section Chapter14Theorem1483

variable {n : ℕ}

private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Local convergence clause (1) for Chapter14 Theorem 14.8.3: if `xStar` solves `F x = 0`,
`F` is semismooth at `xStar`,
and every `V ∈ (∂ F) xStar = ∂F(xStar)` is invertible, then the semismooth Newton
method `(14.8.18)` is well-defined on some positive-radius closed-ball neighborhood of `xStar`. -/
theorem semismoothNewton_exists_wellDefined_closedBall
    (F : Point n → Point n) (xStar : Point n)
    (h_assumptions : HasSemismoothNewtonLocalConvergenceAssumptions F xStar) :
    ∃ r : ℝ, 0 < r ∧
      SemismoothNewtonWellDefinedOnClosedBall F xStar r := by
  rcases newtonStepContractsOnClosedBall F xStar h_assumptions with
    ⟨r, hr, q, hq_nonneg, hq_lt_one, hNonempty, hInvertible, hStepContraction⟩
  refine ⟨r, hr, ?_⟩
  exact
    semismoothNewtonWellDefinedOnClosedBall_of_stepContraction
      F xStar r q hq_nonneg hq_lt_one hNonempty hInvertible
      (fun {x} hx {V} hV ↦ hStepContraction hx hV (hInvertible hx hV))

/-- Local convergence clause (2) for Chapter14 Theorem 14.8.3: under the same hypotheses, every
admissible semismooth Newton
method `(14.8.18)` is convergent to `xStar` on some positive-radius closed-ball neighborhood of
`xStar`. -/
theorem semismoothNewton_exists_converges_closedBall
    (F : Point n → Point n) (xStar : Point n)
    (h_assumptions : HasSemismoothNewtonLocalConvergenceAssumptions F xStar) :
    ∃ r ∈ Set.Ioi (0 : ℝ),
      SemismoothNewtonConvergesOnClosedBall F xStar r := by
  rcases newtonStepContractsOnClosedBall F xStar h_assumptions with
    ⟨r, hr, q, hq_nonneg, hq_lt_one, hNonempty, hInvertible, hStepContraction⟩
  refine ⟨r, hr, ?_⟩
  exact
    semismoothNewtonConvergesOnClosedBall_of_stepContraction
      F xStar r q hq_nonneg hq_lt_one hNonempty hInvertible
      (fun {x} hx {V} hV ↦ hStepContraction hx hV (hInvertible hx hV))

/-- Local convergence clause (3) for Chapter14 Theorem 14.8.3: if, in addition, `F` is
`p`-order semismooth at `xStar`, then
the semismooth Newton method `(14.8.18)` is convergent to `xStar` on some positive-radius
closed-ball neighborhood of `xStar`, and every admissible semismooth Newton method on that
neighborhood satisfies the source eventual estimate
`‖x_(k + 1) - xStar‖ ≤ C * ‖x_k - xStar‖^(1 + p)` on a tail. -/
theorem semismoothNewton_exists_orderConvergence_closedBall_of_orderSemismooth
    (F : Point n → Point n) (xStar : Point n) (p : ℝ)
    (h_assumptions : HasSemismoothNewtonLocalConvergenceAssumptions F xStar)
    (h_order : OrderSemismoothAt F xStar p) :
    ∃ r ∈ Set.Ioi (0 : ℝ),
      SemismoothNewtonConvergesOnClosedBall F xStar r ∧
      SemismoothNewtonHasEventualRpowErrorEstimateOnClosedBall F xStar p r := by
  rcases newtonStepContractsOnClosedBall F xStar h_assumptions with
    ⟨rCon, hrCon, q, hq_nonneg, hq_lt_one, hNonemptyCon, hInvertibleCon, hContraction⟩
  rcases orderSemismoothNewtonStepEstimateOnClosedBall F xStar p h_assumptions h_order with
    ⟨rRate, hrRate, C, hC, hNonemptyRate, hInvertibleRate, hStepEstimateRate⟩
  let r : ℝ := min rCon rRate
  refine ⟨r, lt_min hrCon hrRate, ?_⟩
  -- First package the contraction basin on the common closed ball `Metric.closedBall xStar r`.
  have hConv : SemismoothNewtonConvergesOnClosedBall F xStar r := by
    refine
      semismoothNewtonConvergesOnClosedBall_of_stepContraction
        F xStar r q hq_nonneg hq_lt_one ?_ ?_ ?_
    · intro x hx
      exact hNonemptyCon (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
    · intro x hx V hV
      exact hInvertibleCon (Metric.closedBall_subset_closedBall (min_le_left _ _) hx) hV
    · intro x hx V hV
      have hxCon : x ∈ Metric.closedBall xStar rCon := by
        exact Metric.closedBall_subset_closedBall (min_le_left _ _) hx
      simpa [r, generalizedNewtonStep_eq] using
        hContraction hxCon hV (hInvertibleCon hxCon hV)
  -- Then reuse the inherited well-definedness to package the order-`1 + p` error estimate.
  have hWellDefined : SemismoothNewtonWellDefinedOnClosedBall F xStar r := hConv.wellDefined
  have hStepEstimate :
      ∀ ⦃x : Point n⦄, (hx : x ∈ Metric.closedBall xStar r) →
        ∀ ⦃V : Point n →L[ℝ] Point n⦄, (hV : V ∈ (∂ F) x) →
          ‖generalizedNewtonStep F x V (hWellDefined.selectedOperator_isInvertible hx hV) - xStar‖ ≤
            C * Real.rpow ‖x - xStar‖ (1 + p) := by
    intro x hx V hV
    have hRestricted :=
      stepEstimate_mono_closedBall F xStar p r rRate C (min_le_right _ _) hStepEstimateRate hx hV
        (hWellDefined.selectedOperator_isInvertible hx hV)
    simpa [r, generalizedNewtonStep_eq] using hRestricted
  have hRate : SemismoothNewtonHasEventualRpowErrorEstimateOnClosedBall F xStar p r := by
    exact
      semismoothNewtonHasEventualRpowErrorEstimateOnClosedBall_of_stepEstimate
        F xStar p r C hWellDefined hStepEstimate hC
  exact ⟨hConv, hRate⟩

/-- Chapter14 Theorem 14.8.3: if `xStar` solves the nonsmooth equation `F x = 0`, `F` is locally
Lipschitz and semismooth at `xStar`, and every `V ∈ (∂ F) xStar` is invertible, then the
semismooth Newton method `(14.8.18)` is well-defined and converges to `xStar` on some
positive-radius closed-ball neighborhood of `xStar`. If, in addition, `F` is `p`-order
semismooth at `xStar`, then the same local basin satisfies the source eventual
`(1 + p)`-order error estimate. -/
theorem semismoothNewton_localConvergence
    (F : Point n → Point n) (xStar : Point n)
    (h_assumptions : HasSemismoothNewtonLocalConvergenceAssumptions F xStar) :
    (∃ r ∈ Set.Ioi (0 : ℝ),
      SemismoothNewtonWellDefinedOnClosedBall F xStar r) ∧
      (∃ r ∈ Set.Ioi (0 : ℝ),
        SemismoothNewtonConvergesOnClosedBall F xStar r) ∧
      ∀ p : ℝ, OrderSemismoothAt F xStar p →
        ∃ r ∈ Set.Ioi (0 : ℝ),
          SemismoothNewtonConvergesOnClosedBall F xStar r ∧
            SemismoothNewtonHasEventualRpowErrorEstimateOnClosedBall F xStar p r := by
  refine ⟨?_, ?_, ?_⟩
  · rcases semismoothNewton_exists_wellDefined_closedBall F xStar h_assumptions with ⟨r, hr, hwd⟩
    exact ⟨r, hr, hwd⟩
  · exact semismoothNewton_exists_converges_closedBall F xStar h_assumptions
  · intro p h_order
    exact
      semismoothNewton_exists_orderConvergence_closedBall_of_orderSemismooth
        F xStar p h_assumptions h_order

end Chapter14Theorem1483
