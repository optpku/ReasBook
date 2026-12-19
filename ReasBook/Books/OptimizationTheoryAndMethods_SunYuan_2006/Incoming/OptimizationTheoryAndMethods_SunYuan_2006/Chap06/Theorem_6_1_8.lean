/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_8

noncomputable section

namespace TrustRegionAlgorithm

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

/-- Helper for Chapter06 Theorem 6.1.8: any active iteration of the positive-tolerance clone is
already active for the original exact-stop run. -/
lemma activeAt_of_positiveToleranceVariantActive
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {ε' : ℝ} (hε' : 0 ≤ ε') (hε : A.ε = 0)
    {k : ℕ} (hk : ε' < ‖A.g k‖) :
    A.activeAt k := by
  rw [TrustRegionAlgorithm.activeAt_iff, hε, TrustRegionAlgorithm.gradientNormAt_eq]
  exact lt_of_le_of_lt hε' hk

/-- Helper for Chapter06 Theorem 6.1.8: replace the exact stopping tolerance by a positive
parameter while keeping all iterate, step, model, ratio, and radius data unchanged. -/
def positiveToleranceVariant
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (ε' : ℝ) (hε' : 0 ≤ ε') (hε : A.ε = 0) :
    TrustRegionAlgorithm n f where
  ε := ε'
  η1 := A.η1
  η2 := A.η2
  γ1 := A.γ1
  γ2 := A.γ2
  β₂ := A.β₂
  x0 := A.x0
  ΔMax := A.ΔMax
  Δ0 := A.Δ0
  x := A.x
  s := A.s
  g := A.g
  B := A.B
  r := A.r
  Δ := A.Δ
  epsilon_nonneg := hε'
  eta1_pos := A.eta1_pos
  eta1_le_eta2 := A.eta1_le_eta2
  eta2_lt_one := A.eta2_lt_one
  gamma1_mem := A.gamma1_mem
  gamma2_gt_one := A.gamma2_gt_one
  beta2_mem := A.beta2_mem
  deltaMax_pos := A.deltaMax_pos
  delta0_mem := A.delta0_mem
  x_zero := A.x_zero
  delta_zero := A.delta_zero
  delta_mem := A.delta_mem
  hasGradientAt := A.hasGradientAt
  B_symm := A.B_symm
  step_isApproximateSolution := fun k hk ↦
    A.step_isApproximateSolution k (A.activeAt_of_positiveToleranceVariantActive hε' hε hk)
  ratio_eq := fun k hk ↦
    A.ratio_eq k (A.activeAt_of_positiveToleranceVariantActive hε' hε hk)
  iterate_update := fun k hk ↦
    A.iterate_update k (A.activeAt_of_positiveToleranceVariantActive hε' hε hk)
  radius_update := fun k hk ↦
    A.radius_update k (A.activeAt_of_positiveToleranceVariantActive hε' hε hk)

/-- Helper for Chapter06 Theorem 6.1.8: the positive-tolerance clone keeps the same step radius
sequence. -/
@[simp] lemma positiveToleranceVariant_delta_eq
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (ε' : ℝ) (hε' : 0 ≤ ε') (hε : A.ε = 0) (k : ℕ) :
    (A.positiveToleranceVariant ε' hε' hε).Δ k = A.Δ k :=
  rfl

/-- Helper for Chapter06 Theorem 6.1.8: the positive-tolerance clone keeps the same gradient
sequence. -/
@[simp] lemma positiveToleranceVariant_g_eq
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (ε' : ℝ) (hε' : 0 ≤ ε') (hε : A.ε = 0) (k : ℕ) :
    (A.positiveToleranceVariant ε' hε' hε).g k = A.g k :=
  rfl

/-- Helper for Chapter06 Theorem 6.1.8: the positive-tolerance clone keeps the same successful
and very-successful predicates because it copies `η₁`, `η₂`, and `r`. -/
@[simp] lemma positiveToleranceVariant_verySuccessfulAt_iff
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (ε' : ℝ) (hε' : 0 ≤ ε') (hε : A.ε = 0) (k : ℕ) :
    (A.positiveToleranceVariant ε' hε' hε).verySuccessfulAt k ↔ A.verySuccessfulAt k :=
  Iff.rfl

/-- Helper for Chapter06 Theorem 6.1.8: Assumption `(A₀)` transfers to the positive-tolerance
clone because its subproblems and steps are unchanged. -/
instance positiveToleranceVariant_trustRegionAssumptionA0
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0 f A.x0 A.subproblem A.s]
    (ε' : ℝ) (hε' : 0 ≤ ε') (hε : A.ε = 0) :
    TrustRegionAssumptionA0 f
      (A.positiveToleranceVariant ε' hε' hε).x0
      (A.positiveToleranceVariant ε' hε' hε).subproblem
      (A.positiveToleranceVariant ε' hε' hε).s := by
  let hA0 : TrustRegionAssumptionA0 f A.x0 A.subproblem A.s := inferInstance
  refine
    { hessianOperatorNorm_bounded := ?_
      levelSet_bounded := by simpa [positiveToleranceVariant] using hA0.levelSet_bounded
      contDiffOn_levelSet := by simpa [positiveToleranceVariant] using hA0.contDiffOn_levelSet
      step_norm_bounded := ?_ }
  · simpa [positiveToleranceVariant, TrustRegionAlgorithm.subproblem] using
      hA0.hessianOperatorNorm_bounded
  · simpa [positiveToleranceVariant, TrustRegionAlgorithm.subproblem] using
      hA0.step_norm_bounded

end TrustRegionAlgorithm
