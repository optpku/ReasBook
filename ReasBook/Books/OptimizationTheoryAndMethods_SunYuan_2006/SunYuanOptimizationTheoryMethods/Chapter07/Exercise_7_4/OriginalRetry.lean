/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_4

/-! # An arbitrary predicate cannot certify first-try acceptance

At each positive iterate the residual agrees locally with the identity.
The first trial crosses zero, where that model is inaccurate. The second
trial halves the iterate and is accepted. No accepted step has a positive
multiplier. The old bridge quantified over all predicates and all centers.
-/

noncomputable section
open Filter Matrix Topology
open scoped LeastSquares Matrix.Norms.L2Operator

namespace InexactLM.Retry

def t : Factor := ⟨1/2, by norm_num, by norm_num⟩

abbrev X (k : ℕ) := t.X k

lemma xpos (k : ℕ) : 0 < X k 0 := by
  simpa [X, Factor.X] using pow_pos t.pos k

lemma size (k : ℕ) : 0 < ‖X k‖ ∧ ‖X k‖ ≤ 1 := by
  rw [X, Factor.size]
  exact ⟨pow_pos t.pos k, pow_le_one₀ t.pos.le t.small.le⟩

lemma half (k : ℕ) : ‖X (k+1)‖ = ‖X k‖/2 := by
  rw [X, X, Factor.size, Factor.size, pow_succ]
  simp [t, div_eq_mul_inv]

def R (v : V) : V := if 0 < v 0 then v else X 0

lemma value (k : ℕ) : R (X k) = X k := if_pos (xpos _)

lemma derivative (k : ℕ) : residualJacobianMatrix R (X k) = J (X k) := by
  have he : R =ᶠ[𝓝 (X k)] residual := by
    have ho : Continuous (fun v : V => v 0) := (EuclideanSpace.proj _).continuous
    filter_upwards [ho.continuousAt.eventually (lt_mem_nhds (xpos k))] with v hv
    exact if_pos hv
  unfold J residualJacobianMatrix
  rw [he.fderiv_eq]

abbrev F := nonlinearLeastSquaresObjective R

lemma objective (v : V) : F v = 1/2 * ‖R v‖^2 := feq _

def attempt (k j : ℕ) : V := if j = 0 then (-3/2:ℝ) • X k else t.step k

lemma first (k : ℕ) : X k + attempt k 0 = -X (k+1) := by
  rw [X, X, t.update]
  simp [attempt, X, Factor.step, t]
  module

lemma second (k : ℕ) : X k + attempt k 1 = X (k+1) := (t.update k).symm

lemma scale (k j : ℕ) : ‖X k + attempt k j‖ = ‖X k‖ / 2 := by
  by_cases hj : j = 0
  · rw [hj, first, norm_neg, half]
  · rw [attempt, if_neg hj, ← t.update, ← X, half]

def radius (k j : ℕ) := (if j = 0 then 4 else 2 : ℝ) * ‖X k‖

lemma radius_mem (k j : ℕ) : radius k j ∈ Set.Ioc (0:ℝ) 5 := by
  have h := size k
  unfold radius
  split <;> constructor <;> linarith

lemma inside (k j : ℕ) : ‖attempt k j‖ < radius k j := by
  have h := (size k).1
  simp only [radius, attempt, Factor.step, t, X] at *
  split <;> norm_num [norm_smul] <;> linarith

abbrev trial (k j : ℕ) := leastSquaresTrustRegionSubproblem
  (residualJacobianMatrix R (X k)) (R (X k)) (radius k j) (radius_mem k j).1

lemma predicted (k j : ℕ) (v : V) :
    (trial k j).predictedReduction v = 1/2 * ‖X k‖^2 - 1/2 * ‖X k + v‖^2 := by
  unfold trial
  rw [value, derivative]
  exact pred _ _

lemma approx (k j : ℕ) :
    (trial k j).isApproximateSolution (3/4) (attempt k j) := by
  refine ⟨?_, Or.inr ?_⟩
  · rw [TrustRegionSubproblem.feasibleSet, Metric.mem_closedBall, dist_zero_right]
    exact (inside k j).le
  rw [TrustRegionSubproblem.hasFractionCauchyDecrease, predicted, predicted, scale]
  nlinarith [sq_nonneg (‖X k + (trial k j).cauchyPoint‖)]

lemma rejected (k : ℕ) :
    (trial k 0).reductionRatio (X k) F (attempt k 0) < 1/4 := by
  rw [TrustRegionSubproblem.reductionRatio, TrustRegionSubproblem.actualReduction,
    first, objective, objective, predicted, scale, value]
  have hn : R (-X (k+1)) = X 0 := if_neg (by simp [(xpos (k+1)).le])
  have h0 : ‖X 0‖ = 1 := by rw [X, Factor.size, pow_zero]
  rw [hn, h0, div_lt_iff₀ (by nlinarith [sq_pos_of_pos (size k).1])]
  nlinarith [(size k).2, (size k).1]

lemma accepted (k : ℕ) :
    (trial k 1).reductionRatio (X k) F (attempt k 1) = 1 := by
  rw [TrustRegionSubproblem.reductionRatio, TrustRegionSubproblem.actualReduction,
    second, objective, objective, value, value, predicted, second, half]
  exact div_self (by nlinarith [sq_pos_of_pos (size k).1])

def trajectory : TrustRegionLevenbergMarquardtAlgorithm R (residualJacobianMatrix R) where
  ε := 0
  η1 := 1/4
  η2 := 1/2
  γ1 := 1/2
  γ2 := 2
  β₂ := 3/4
  x0 := X 0
  ΔBar := 5
  Δ0 := radius 0 0
  x := X
  Δ := fun k => radius k 0
  acceptIndex := fun _ => 1
  trialRadius := radius
  step := attempt
  epsilon_nonneg := le_rfl
  eta1_pos := by norm_num
  eta1_le_eta2 := by norm_num
  eta2_lt_one := by norm_num
  gamma1_mem := by constructor <;> norm_num
  gamma2_gt_one := by norm_num
  beta2_mem := by constructor <;> norm_num
  deltaBar_pos := by norm_num
  delta0_mem := by norm_num [radius, X, Factor.size]
  x_zero := rfl
  delta_zero := rfl
  delta_mem k := radius_mem k 0
  trialRadius_initial _ _ := rfl
  attempt_radius_mem k j _ _ := radius_mem k j
  attempt_isApproximateSolution k j _ _ := approx k j
  rejected_ratio_lt_eta1 k j _ hj := by
    obtain rfl : j = 0 := by omega
    exact rejected k
  rejected_radius_update k j _ hj := by
    obtain rfl : j = 0 := by omega
    norm_num [radius]
    ring
  accepted_ratio_ge_eta1 k _ := (accepted k).symm ▸ (by norm_num : (1:ℝ)/4 ≤ 1)
  iterate_update k _ := (second k).symm
  radius_update k _ := by
    rw [if_neg (fun h => (inside k 1).ne h.2)]
    norm_num [radius, half]
    ring

lemma active (k : ℕ) : trajectory.activeAt k := by
  change 0 < trustRegionLevenbergMarquardtGradientNorm R (residualJacobianMatrix R) (X k)
  unfold trustRegionLevenbergMarquardtGradientNorm
  rw [value, derivative]
  change 0 < trustRegionLevenbergMarquardtGradientNorm residual J (X k)
  rw [grad_norm]
  exact (size k).1

lemma exclude (k : ℕ) {μ : ℝ} (hm : IsLevenbergMarquardtTrustRegionMultiplier
    (residualJacobianMatrix R (trajectory k)) (R (trajectory k))
    (trajectory.trialRadius k (trajectory.acceptIndex k))
    (trajectory.step k (trajectory.acceptIndex k)) μ) (hp : 0 < μ) : False :=
  (mul_pos hp (sub_pos.mpr (inside k 1))).ne hm.complementarySlackness.symm

def center : V := (3:ℝ) • X 0

lemma outside (k : ℕ) : trajectory k ∉ Metric.ball center 1 := by
  intro h
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at h
  have hl := norm_sub_norm_le center (X k)
  have hc : ‖center‖ = 3 := by norm_num [center, norm_smul, X, Factor.size]
  change ‖center - X k‖ < 1 at h
  linarith [(size k).2]

lemma bound (k : ℕ) : ‖gaussNewtonNormalMatrix R (trajectory k)‖ ≤ 1 := by
  change ‖gaussNewtonNormalMatrix R (X k)‖ ≤ 1
  rw [gaussNewtonNormalMatrix_eq, derivative, jac, transpose_one, one_mul, norm_one]

local notation "Point" => V
local notation "ResidualVector" => V

/-- The original assertion for scalar residuals and scalar inputs. -/
def FirstTry : Prop :=
  ∀ (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (P : ℕ → Prop)
    (xStar : Point)
    {lamPositive δPositive BOp : ℝ}
    (_hPositiveAcceptedExpansion :
      ∀ᶠ k : ℕ in atTop,
        ∀ {μ : ℝ},
          IsLevenbergMarquardtTrustRegionMultiplier
            (residualJacobianMatrix r (run k))
            (r (run k))
            (run.trialRadius k (run.acceptIndex k))
            (run.step k (run.acceptIndex k))
            μ →
          run (k + 1) = run k + run.step k (run.acceptIndex k) →
            0 < μ →
            run.Δ (k + 1) = run.γ2 * run.trialRadius k (run.acceptIndex k))
    (_hPositiveRetry0LocalModelData :
      ∀ᶠ k : ℕ in atTop,
        ∀ {μ : ℝ},
          IsLevenbergMarquardtTrustRegionMultiplier
            (residualJacobianMatrix r (run k))
            (r (run k))
            (run.trialRadius k (run.acceptIndex k))
            (run.step k (run.acceptIndex k))
            μ →
          run (k + 1) = run k + run.step k (run.acceptIndex k) →
            0 < μ →
            run (k + 1) ∈ Metric.ball xStar δPositive ∧
              run (k + 1) + run.step (k + 1) 0 ∈ Metric.ball xStar δPositive ∧
              IsUnit (gaussNewtonNormalMatrix r (run (k + 1))) ∧
              ‖(gaussNewtonNormalMatrix r (run (k + 1)))⁻¹‖ ≤ 1 / lamPositive)
    (_hNextOperatorBoundTail :
      ∀ᶠ k : ℕ in atTop,
        ‖gaussNewtonNormalMatrix r (run (k + 1))‖ ≤ BOp)
    (_hRetry0ModelErrorBound :
      ∀ k : ℕ,
        ∀ hkNext : run.activeAt (k + 1),
          run (k + 1) ∈ Metric.ball xStar δPositive →
          run (k + 1) + run.step (k + 1) 0 ∈ Metric.ball xStar δPositive →
            |TrustRegionSubproblem.actualReduction
                  (run (k + 1))
                  (nonlinearLeastSquaresObjective r)
                  (run.step (k + 1) 0) -
                (run.subproblem (k + 1) 0 hkNext (Nat.zero_le _)).predictedReduction
                  (run.step (k + 1) 0)| ≤
              (1 - run.η2) * ((lamPositive / 2 : ℝ) * ‖run.step (k + 1) 0‖ ^ (2 : ℕ)))
    (_hPositiveRetry0PosDefTail :
      ∀ᶠ k : ℕ in atTop,
        ∀ {μ : ℝ},
          IsLevenbergMarquardtTrustRegionMultiplier
            (residualJacobianMatrix r (run k))
            (r (run k))
            (run.trialRadius k (run.acceptIndex k))
            (run.step k (run.acceptIndex k))
            μ →
          run (k + 1) = run k + run.step k (run.acceptIndex k) →
            0 < μ →
            (gaussNewtonNormalMatrix r (run (k + 1))).PosDef)
    (_hLamPositive : 0 < lamPositive)
    (_hδPositive : 0 < δPositive)
    (_hPositiveTailData :
      ∀ᶠ k : ℕ in atTop,
        ∀ μ : ℝ,
          IsLevenbergMarquardtTrustRegionMultiplier
            (residualJacobianMatrix r (run k))
            (r (run k))
            (run.trialRadius k (run.acceptIndex k))
            (run.step k (run.acceptIndex k))
            μ →
          run (k + 1) = run k + run.step k (run.acceptIndex k) →
          0 < μ →
          run.activeAt k ∧
            run.activeAt (k + 1) ∧
            ‖run.step k (run.acceptIndex k)‖ < δPositive ∧
            run k ∈ Metric.ball xStar δPositive ∧
            run (k + 1) ∈ Metric.ball xStar δPositive ∧
            IsUnit
              (gaussNewtonNormalMatrix r (run k) + μ •
                (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
            ‖(gaussNewtonNormalMatrix r (run k) + μ •
                (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹‖ ≤
              1 / lamPositive),
    ∀ᶠ k : ℕ in atTop,
      (P k →
        ∀ hkNext : run.activeAt (k + 1),
          run.η1 ≤
            (run.subproblem (k + 1) 0 hkNext (Nat.zero_le _)).reductionRatio
              (run (k + 1))
              (nonlinearLeastSquaresObjective r)
              (run.step (k + 1) 0)) ∧
      (∀ {μ : ℝ},
          IsLevenbergMarquardtTrustRegionMultiplier
            (residualJacobianMatrix r (run k))
            (r (run k))
            (run.trialRadius k (run.acceptIndex k))
            (run.step k (run.acceptIndex k))
            μ →
          run (k + 1) = run k + run.step k (run.acceptIndex k) →
          0 < μ →
          P (k + 1))

theorem not_trustRegionLm_eventuallyGaussNewtonTailBranchBridge : ¬ FirstTry := by
  intro h
  have ht := h R trajectory (fun _ => True) center
    (lamPositive := 1) (δPositive := 1) (BOp := 1)
    (Eventually.of_forall fun k _ hm _ hp => (exclude k hm hp).elim)
    (Eventually.of_forall fun k _ hm _ hp => (exclude k hm hp).elim)
    (Eventually.of_forall fun k => bound (k+1))
    (fun k _ hx => (outside (k+1) hx).elim)
    (Eventually.of_forall fun k _ hm _ hp => (exclude k hm hp).elim)
    zero_lt_one zero_lt_one
    (Eventually.of_forall fun k _ hm _ hp => (exclude k hm hp).elim)
  obtain ⟨k, hk⟩ := ht.exists
  exact (rejected (k+1)).not_ge (hk.1 trivial (active _))

end InexactLM.Retry
