/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_4
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2.Bridge
import SunYuanOptimizationTheoryMethods.Chapter12.SmoothExactPenaltyMethodSourceRun
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_5_extra_2

noncomputable section

section

variable {n m : ℕ}

private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Helper for Chapter12 Lemma 12.7.4: on a live stage with `σ_(k,0) = initialSigma`, the
initial trial model `Φ_(k,0)` is exactly the full-step trial path with `β = 1`. -/
theorem fullStepTrialPath_eq_at_initialSigma
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k)
    (hSigma0 : method.sigma k 0 = method.initialSigma) :
    ∃ Aplus : Point n → Matrix (Fin m) (Fin n) ℝ,
      isConstraintJacobianPseudoInverseField problem.constraintVector Aplus ∧
        ∀ α : ℝ,
          method.phi k 0 α =
            smoothExactPenaltyTrialPath
              problem
              Aplus
              (method.iterate k)
              (method.searchDirection k)
              1
              method.initialSigma
              α := by
  rcases method.isFor with
    ⟨Aplus, hAplus, _hSubproblemObjective, _hConstraintValue, hPhi, _hSigmaBridge,
      _hConstraintJacobian⟩
  refine ⟨Aplus, hAplus, ?_⟩
  intro α
  -- Normalize the live index-`0` trial model to the source full-step parameters.
  simpa [method.beta_zero_at hk hNotTerminated, hSigma0, one_mul] using hPhi k 0 α

/-- Helper for Chapter12 Lemma 12.7.4: after the same normalization, the full-step trial drop
is the drop of the explicit `smoothExactPenaltyTrialPath`. -/
theorem fullStepTrialDrop_eq_at_initialSigma
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k)
    (hSigma0 : method.sigma k 0 = method.initialSigma) :
    ∃ Aplus : Point n → Matrix (Fin m) (Fin n) ℝ,
      isConstraintJacobianPseudoInverseField problem.constraintVector Aplus ∧
        method.phi k 0 1 - method.phi k 0 0 =
          smoothExactPenaltyTrialPath
              problem
              Aplus
              (method.iterate k)
              (method.searchDirection k)
              1
              method.initialSigma
              1 -
            smoothExactPenaltyTrialPath
              problem
              Aplus
              (method.iterate k)
              (method.searchDirection k)
              1
              method.initialSigma
              0 := by
  rcases
      fullStepTrialPath_eq_at_initialSigma
        (problem := problem)
        (method := method)
        hk
        hNotTerminated
        hSigma0 with
    ⟨Aplus, hAplus, hPath⟩
  refine ⟨Aplus, hAplus, ?_⟩
  -- Rewrite both trial evaluations through the same explicit path.
  rw [hPath 1, hPath 0]

/-- Helper for Chapter12 Lemma 12.7.4: the recorded derivative `Φ'_(k,0)(0)` is the derivative
of the normalized full-step trial path. -/
theorem fullStepTrialDeriv_eq_at_initialSigma
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k)
    (hSigma0 : method.sigma k 0 = method.initialSigma) :
    ∃ Aplus : Point n → Matrix (Fin m) (Fin n) ℝ,
      isConstraintJacobianPseudoInverseField problem.constraintVector Aplus ∧
        method.phiDerivAtZero k 0 =
          deriv
            (fun α : ℝ ↦
              smoothExactPenaltyTrialPath
                problem
                Aplus
                (method.iterate k)
                (method.searchDirection k)
                1
                method.initialSigma
                α)
            0 := by
  rcases
      fullStepTrialPath_eq_at_initialSigma
        (problem := problem)
        (method := method)
        hk
        hNotTerminated
        hSigma0 with
    ⟨Aplus, hAplus, hPath⟩
  refine ⟨Aplus, hAplus, ?_⟩
  have hFun :
      method.phi k 0 =
        fun α : ℝ ↦
          smoothExactPenaltyTrialPath
            problem
            Aplus
            (method.iterate k)
            (method.searchDirection k)
            1
            method.initialSigma
            α := by
    funext α
    exact hPath α
  -- Transport the derivative owner through the normalized path equality.
  calc
    method.phiDerivAtZero k 0 = deriv (method.phi k 0) 0 :=
      method.phiDerivAtZero_eq_deriv k 0
    _ =
        deriv
          (fun α : ℝ ↦
            smoothExactPenaltyTrialPath
              problem
              Aplus
              (method.iterate k)
              (method.searchDirection k)
              1
            method.initialSigma
            α)
          0 := by
            exact congrArg (fun f : ℝ → ℝ ↦ deriv f 0) hFun
