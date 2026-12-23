/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_5_1

/-! # Theorem 13.5.1 at radius zero

Under (13.5.10) the residual bound is slack at the unique feasible
point of the zero-radius subproblem. Its multipliers exist exactly for
zero linear term, and in that case the trust-region multiplier is arbitrary.
This also removes a redundant positivity hypothesis in the second assertion.
-/

open Matrix

noncomputable section

variable {m n : ℕ} {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m}
  {c : ConstraintVector m} {Δ ξ : ℝ} {dStar : StepVector n}

theorem cdtXiMin_zero (c : ConstraintVector m) (A : JacobianMatrix n m) :
    cdtXiMin 0 c A = ‖c‖ := by
  have h : cdtResidualNormValues 0 c A = {‖c‖} := by
    ext t
    constructor
    · rintro ⟨d, hd, rfl⟩
      rw [norm_le_zero_iff.mp hd]
      simp [cdtConstraintResidual]
    · rintro (rfl : t = ‖c‖)
      exact ⟨0, by simp, by simp [cdtConstraintResidual]⟩
  rw [cdtXiMin, h, csInf_singleton]

theorem isCdtSolution_zero_radius (B : MatrixN n) (g : StepVector n)
    (A : JacobianMatrix n m) (h : ‖c‖ ≤ ξ) : IsCdtSolution B g A c 0 ξ 0 := by
  refine ⟨⟨by simp, by simpa [cdtConstraintResidual] using h⟩, ?_⟩
  apply isMinOn_iff.mpr
  intro d hd
  have he : d = 0 := norm_le_zero_iff.mp hd.1
  rw [he]

/-- All pairs at the zero-radius solution under the strict residual bound. -/
theorem isCdtOptimalityPair_zero_radius_iff {a b : ℝ} (h : ‖c‖ < ξ) :
    IsCdtOptimalityPair B g A c 0 ξ 0 a b ↔ 0 ≤ a ∧ b = 0 ∧ g = 0 := by
  constructor
  · intro hp
    have hc := hp.residualComplementarity
    simp only [cdtConstraintResidual, map_zero, add_zero] at hc
    have hb := (mul_eq_zero.mp hc).resolve_right (sub_pos.mpr h).ne'
    refine ⟨hp.lambda_nonneg, hb, ?_⟩
    simpa [hb, eq_comm] using hp.stationarity
  · rintro ⟨ha, rfl, rfl⟩
    exact ⟨ha, le_rfl, by simp, by simp, by simp⟩

/-- Exact criterion for the multiplier-existence conclusion of Theorem
13.5.1, with no sign condition on the radius besides feasibility. -/
theorem existsCdtOptimalityMultipliers_iff (hB : B.IsSymm)
    (hConstraintQualification : cdtXiMin Δ c A < ξ)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar) :
    (∃ a b : ℝ, IsCdtOptimalityPair B g A c Δ ξ dStar a b) ↔ 0 < Δ ∨ g = 0 := by
  rcases lt_or_eq_of_le ((norm_nonneg dStar).trans hSolution.1.1) with hΔ | rfl
  · exact iff_of_true (existsCdtOptimalityMultipliers hB ⟨hΔ, hConstraintQualification⟩
      hSolution) (.inl hΔ)
  rw [cdtXiMin_zero] at hConstraintQualification
  have hd : dStar = 0 := norm_le_zero_iff.mp hSolution.1.1
  subst dStar
  constructor
  · rintro ⟨a, b, hp⟩
    exact .inr ((isCdtOptimalityPair_zero_radius_iff hConstraintQualification).mp hp).2.2
  · intro hg
    exact ⟨0, 0, (isCdtOptimalityPair_zero_radius_iff hConstraintQualification).mpr
      ⟨le_rfl, rfl, hg.resolve_left (lt_irrefl _)⟩⟩

/-- Every nonzero linear term gives a counterexample if the trust-region
radius is allowed to vanish. -/
theorem cdt_zero_radius_no_multipliers (B : MatrixN n) (A : JacobianMatrix n m)
    (hg : g ≠ 0) (hc : ‖c‖ < ξ) :
    cdtXiMin 0 c A < ξ ∧ IsCdtSolution B g A c 0 ξ 0 ∧
      ¬ ∃ a b : ℝ, IsCdtOptimalityPair B g A c 0 ξ 0 a b := by
  refine ⟨by rwa [cdtXiMin_zero], isCdtSolution_zero_radius B g A hc.le, ?_⟩
  rintro ⟨a, b, hp⟩
  exact hg ((isCdtOptimalityPair_zero_radius_iff hc).mp hp).2.2

/-- The eigenvalue conclusion under the strict residual bound (13.5.10).
Uniqueness of the multipliers rules out a zero radius. -/
theorem cdtShiftedHessianHasAtMostOneNegativeEigenvalue_of_unique
    {lambdaStar muStar : ℝ} (hB : B.IsSymm)
    (hConstraintQualification : cdtXiMin Δ c A < ξ)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hUnique : ∀ {a b}, IsCdtOptimalityPair B g A c Δ ξ dStar a b →
      a = lambdaStar ∧ b = muStar) :
    (cdtShiftedHessian B A lambdaStar muStar).HasAtMostOneNegativeEigenvalue := by
  rcases lt_or_eq_of_le ((norm_nonneg dStar).trans hSolution.1.1) with hΔ | rfl
  · exact cdtShiftedHessianHasAtMostOneNegativeEigenvalue_of_uniqueMultipliers hB
      ⟨hΔ, hConstraintQualification⟩ hSolution hOptimality hUnique
  rw [cdtXiMin_zero] at hConstraintQualification
  have hd : dStar = 0 := norm_le_zero_iff.mp hSolution.1.1
  subst dStar
  obtain ⟨ha, hb, hg⟩ := (isCdtOptimalityPair_zero_radius_iff
    hConstraintQualification).mp hOptimality
  have hp : IsCdtOptimalityPair B g A c 0 ξ 0 (lambdaStar + 1) muStar :=
    (isCdtOptimalityPair_zero_radius_iff hConstraintQualification).mpr
      ⟨add_nonneg ha zero_le_one, hb, hg⟩
  have hcontra := (hUnique hp).1
  linarith

end
