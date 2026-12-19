/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_4_3

/-! Sun and Yuan, Algorithm 7.4.2 (p. 378).
For σ = 3/4 the printed tolerance allows a step of length Δ/4, so even a
perfect prediction may halve the radius. The identity residual in dimension
one realizes this failure with the exact scaling (7.4.24) and the actual
damped minimizer, not merely a step satisfying a norm inequality. -/

open Filter Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace MoreTolerance

abbrev X := EuclideanSpace ℝ (Fin 1)
abbrev A := Matrix (Fin 1) (Fin 1) ℝ
def v (y : ℝ) : X := WithLp.toLp 2 (fun _ ↦ y)
def d : Fin 1 → ℝ := fun _ ↦ 1
def rad (k : ℕ) := (1 / 2 : ℝ) ^ k
def x (k : ℕ) := 2 + rad k / 2
def s (k : ℕ) := -rad k / 4
def mu (k : ℕ) := 4 * x k / rad k - 1

lemma pos (k) : 0 < rad k := by unfold rad; positivity
lemma small (k) : rad k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma xpos (k) : 2 < x k := by unfold x; linarith [pos k]
lemma mpos (k) : 0 < mu k := by
  unfold mu
  rw [sub_pos, lt_div_iff₀ (pos k)]
  linarith [small k, xpos k]

lemma normX (w : X) : ‖w‖ = |w 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

@[simp] lemma v0 (c : ℝ) : v c 0 = c := rfl

@[simp] lemma scale : moreScalingMatrix d = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [moreScalingMatrix, d]

@[simp] lemma scaled (w : X) : moreScaledStepNorm d w = |w 0| := by
  simp [moreScaledStepNorm, normX]

lemma vadd (a b : ℝ) : v a + v b = v (a + b) := rfl
lemma vnext (k) : v (x (k + 1)) = v (x k) + v (s k) := by
  rw [vadd]
  congr 1
  unfold x s rad
  rw [pow_succ]
  ring

lemma jac (w : X) : LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
    (fderiv ℝ (id : X → X) w).toLinearMap = 1 := by
  rw [fderiv_id]
  change LinearMap.toMatrix _ _ LinearMap.id = 1
  rw [LinearMap.toMatrix_id]

lemma act (w : X) : Matrix.toEuclideanLin (1 : A) w = w := by
  simp

lemma step (k) : (1 + mu k) * s k = -x k := by
  unfold mu s
  have := (pos k).ne'
  field_simp
  ring

lemma minimizer (k) : IsMoreDampedLeastSquaresStep 1 (v (x k)) d (mu k) (v (s k)) := by
  intro w _
  change moreDampedLeastSquaresObjective 1 (v (x k)) d (mu k) (v (s k)) ≤ moreDampedLeastSquaresObjective 1 (v (x k)) d (mu k) w
  simp only [moreDampedLeastSquaresObjective_eq_regularizedObjective _ _ _ (mpos k).le,
    scale, act, normX,
    PiLp.add_apply, v0, sq_abs]
  have H : 0 ≤ (1 + mu k) * (w 0 - s k) ^ 2 :=
    mul_nonneg (by linarith [mpos k]) (sq_nonneg _)
  linarith only [H, congrArg (fun t ↦ t * (w 0 - s k)) (step k)]

lemma pseudo (w : X) : morePseudoinverseStep 1 w = -w := by
  have h := morePseudoinverseStep_isMinOn_univ 1 w (Set.mem_univ (-w))
  change 1 / 2 * ‖Matrix.toEuclideanLin (1 : A) (morePseudoinverseStep 1 w) + w‖ ^ 2 ≤
    1 / 2 * ‖Matrix.toEuclideanLin (1 : A) (-w) + w‖ ^ 2 at h
  simp only [act, neg_add_cancel, norm_zero] at h
  apply eq_neg_of_add_eq_zero_left
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (morePseudoinverseStep 1 w + w)])

lemma model (w z : X) : trustRegionLevenbergMarquardtModel 1 w z = 1 / 2 * ‖z + w‖ ^ 2 := by
  unfold trustRegionLevenbergMarquardtModel
  rw [act]

lemma prediction (k) : 0 < morePredictedReduction 1 (v (x k)) (v (s k)) := by
  simp only [morePredictedReduction, model, zero_add, normX, PiLp.add_apply, v0, sq_abs]
  unfold s
  nlinarith [pos k, xpos k, small k, mul_le_mul_of_nonneg_right (small k) (pos k).le,
    mul_le_mul_of_nonneg_right (xpos k).le (pos k).le]

lemma hlen (k) : |s k| = rad k / 4 := by
  rw [abs_of_nonpos]
  · unfold s;ring
  · unfold s;linarith [pos k]

lemma scalingNext : d = moreScalingUpdate d (1 : A) := by
  funext j
  fin_cases j
  simp [moreScalingUpdate, moreJacobianColumnNorm, d, normX, Matrix.one_apply]

def it (k : ℕ) :
    MoreLevenbergMarquardtIterationAtSigma (3/4) (id : X → X) (v (x k)) (rad k) d where
  sigma := 3/4
  mu := mu k
  step := v (s k)
  rho := 1
  xNext := v (x (k + 1))
  jacobianNext := 1
  deltaNext := rad (k + 1)
  scalingNext := d
  sigma_mem_Ioo := by norm_num
  delta_pos := pos k
  scalingMatrix_posDef := (moreScalingMatrix_isPositiveDefiniteDiagonal_iff _).mpr fun _ ↦
    zero_lt_one
  step_case := by
    simp only [id_eq, jac, pseudo, scaled, PiLp.neg_apply, v0, abs_neg,
      abs_of_pos (show 0 < x k by linarith [xpos k])]
    rw [if_neg (by linarith [xpos k, small k])]
    refine ⟨mpos k, minimizer k, ?_, ?_⟩ <;> rw [scaled, v0, hlen] <;> linarith [pos k]
  predictedReduction_pos := by rw [jac]; exact prediction k
  rho_eq := by
    rw [jac, id_eq]
    symm
    apply (div_eq_one_iff_eq (prediction k).ne').mpr
    simp [TrustRegionSubproblem.actualReduction, nonlinearLeastSquaresObjective_eq_half_norm_sq,
      morePredictedReduction, model, add_comm]
  xNext_eq_of_small_ratio := by norm_num
  jacobianNext_eq_of_small_ratio := by norm_num
  xNext_eq_of_large_ratio := fun _ ↦ vnext k
  jacobianNext_eq_of_large_ratio := fun _ ↦ (jac _).symm
  deltaNext_mem_of_ratio_le_quarter := by norm_num
  deltaNext_eq_of_expansion := by
    intro _
    rw [scaled, v0, hlen]
    unfold rad
    rw [pow_succ]
    ring
  scalingNext_eq := MoreTolerance.scalingNext
  sigma_eq := rfl

def run : MoreLevenbergMarquardtSequence (id : X → X) where
  sigma := 3/4
  sigma_mem_Ioo := by norm_num
  x k := v (x k)
  Δ := rad
  d _ := d
  iteration := it
  x_succ _ := rfl
  delta_succ _ := rfl
  scaling_succ _ := rfl

lemma grad (k) : ‖moreLevenbergMarquardtScaledGradient run k‖ = x k := by
  have hJ : moreLevenbergMarquardtJacobian run k = 1 := jac _
  have hD : moreLevenbergMarquardtScalingMatrix run k = 1 := scale
  rw [moreLevenbergMarquardtScaledGradient, hJ, hD]
  simp only [trustRegionLevenbergMarquardtGradient, inv_one, mul_one, transpose_one, act]
  exact (normX (v (x k))).trans (abs_of_pos (show 0 < x k by linarith [xpos k]))

theorem identity_limit :
    ContDiff ℝ 1 (id : X → X) ∧
    run.sigma = 3/4 ∧
    liminf (fun k ↦ ‖moreLevenbergMarquardtScaledGradient run k‖) atTop = 2 := by
  refine ⟨contDiff_id, rfl, ?_⟩
  simp_rw [grad]
  apply Tendsto.liminf_eq
  have hrad : Tendsto rad atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa [x] using (tendsto_const_nhds (x := (2 : ℝ)) (f := atTop)).add (hrad.div_const 2)

/-- This run violates even the eventual lower-bound version of the old lemma. -/
theorem not_noPositiveEventualLowerBound_scaledGradient :
    ¬ ∀ (r : X → X), ContDiff ℝ 1 r → ∀ (seq : MoreLevenbergMarquardtSequence r),
      ∀ ε > 0, ¬ ∀ᶠ k : ℕ in atTop, ε ≤ ‖moreLevenbergMarquardtScaledGradient seq k‖ := by
  intro h
  apply h id contDiff_id run 2 (by norm_num)
  exact Eventually.of_forall fun k => by rw [grad]; exact (xpos k).le

end MoreTolerance
