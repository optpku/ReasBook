/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_7_5.Adaptive
import ReasLib.Analysis.Calculus.Gradient.Hessian
import ReasLib.Optimization.Algorithms.SQP.PowellYuan.Slope
import ReasLib.Optimization.EqualityConstrained.Problem.Gradient
import Mathlib.Tactic

/-!
# Increasing the Powell–Yuan penalty only after a failed test

The trial derivative depends affinely on the penalty. Test the incoming
penalty with this slope at the same trial step. If every attempted trial
would pass, use the incoming value throughout. Any change after a failure
must result in a fixed minimum net increase at acceptance. No penalty
bound, threshold, or Lipschitz estimate is required of the caller.
-/

noncomputable section

namespace AdaptivePowellYuan

open ContinuousLinearMap Filter Set

variable {n m : ℕ} {q : EqualityConstrainedProblem n m} {p : SmoothExactPenaltyMethod n m}

def quadratic (p : SmoothExactPenaltyMethod n m) (k : ℕ) :=
  inner ℝ (p.searchDirection k) (p.hessianOperator k (p.searchDirection k))

def residual (p : SmoothExactPenaltyMethod n m) (k : ℕ) := ‖p.constraintValue k‖

def unpenalized (p : SmoothExactPenaltyMethod n m) (k i : ℕ) :=
  p.phiDerivAtZero k i + p.sigma k i * (residual p k)^2

/-- Test whether the derivative at the incoming penalty passes (12.7.7).
The derivative stored in the run is for the actual trial penalty. -/
def incomingPasses (p : SmoothExactPenaltyMethod n m) (k i : ℕ) :=
  PowellYuanMethod.slopeTest (quadratic p k) (residual p k) (unpenalized p k i)
    (p.sigmaStart k)

/-- A decision rule stated only in terms of data at executed trials. -/
def ReusePassing (p : SmoothExactPenaltyMethod n m) (jump : ℝ) :=
  p.IncreaseOnFailure jump (quadratic p) (residual p) (unpenalized p)

theorem reusePassing_iff {jump : ℝ} :
    ReusePassing p jump ↔ 0 < jump ∧
      (∀ k, p.Live k → ∀ i, i ≤ p.acceptedInnerIndex k → 0 < p.sigma k i) ∧
      ∀ k, p.Live k →
        (∀ i, i ≤ p.acceptedInnerIndex k → p.sigma k i = p.sigmaStart k) ∨
        p.sigmaStart k + jump ≤ p.acceptedPenaltyParameter k ∧
          ∃ i, i ≤ p.acceptedInnerIndex k ∧ ¬incomingPasses p k i :=
  ⟨fun h => ⟨h.jump_pos,h.positive,h.change⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

def estimate (q : EqualityConstrainedProblem n m) (x : Point n) : Point m :=
  (q.constraintGradientOperator x).gramLeftInverse (gradient q.objective x)

namespace Regular

variable (h : Regular q p)
include h

theorem injective (x : Point n) : Function.Injective (q.constraintGradientOperator x) :=
  h.rank x

theorem match_estimate (P : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hP : isConstraintJacobianPseudoInverseField q.constraintVector P) (x : Point n) :
    fletcherMultiplierEstimate1023 q.objective P x = estimate q x := by
  have he := fletcherMultiplierEstimateNormalEquation q P hP x
  rw [toEuclideanLin_mul_apply] at he
  have ha (v : Point n) : adjoint (q.constraintGradientOperator x) v =
      Matrix.toEuclideanLin (q.constraintGradientMatrix x).transpose v :=
    DFunLike.congr_fun (q.adjoint_constraintGradientOperator x) v
  symm
  rw [estimate,gramLeftInverse_eq_iff (h.injective x),ha,ha]
  exact he.symm

theorem subproblem {k : ℕ} (hk : 1 ≤ k) :
    isSqpSubproblemSolution (gradient q.objective (p.iterate k)) (p.hessianOperator k)
      (q.constraintGradientOperator (p.iterate k)) (q.constraintVector (p.iterate k))
      (p.searchDirection k) := by
  obtain ⟨_,_,ho,hc,_,_,hj⟩ := h.linked
  have ha : p.constraintJacobian (p.iterate k) = q.constraintGradientOperator (p.iterate k) :=
    ContinuousLinearMap.ext fun v =>
      (hj _ v).trans (q.constraintGradientOperator_apply _ v).symm
  have he (v : Point n) :
      v.ofLp ∈ (p.sqpSubproblem k).feasibleSet ↔
        satisfiesSqpLinearizedConstraints (q.constraintGradientOperator (p.iterate k))
          (q.constraintVector (p.iterate k)) v := by
    rw [p.sqpSubproblem_mem_iff,ha,hc,satisfiesSqpLinearizedConstraints]
  have hs := p.direction_solution_at hk
  refine ⟨(he _).mp hs.1,fun v hv => ?_⟩
  rw [← ho,← ho]
  exact hs.2 ((he v).mpr hv)

theorem constraint_eq (k : ℕ) : p.constraintValue k = q.constraintVector (p.iterate k) := by
  obtain ⟨_,_,_,hc,_⟩ := h.linked
  exact hc k

theorem slope_expression (hf : ContDiff ℝ 2 q.objective)
    (hc : ∀ i, ContDiff ℝ 2 (q.constraint i)) {k i : ℕ}
    (hk : p.Live k) (hi : i ≤ p.acceptedInnerIndex k) :
    unpenalized p k i = inner ℝ (gradient q.objective (p.iterate k)) (p.searchDirection k) +
      inner ℝ (estimate q (p.iterate k)) (q.constraintVector (p.iterate k)) -
      inner ℝ (estimate q (p.iterate k + p.beta k i • p.searchDirection k) -
        estimate q (p.iterate k)) (q.constraintVector (p.iterate k)) / p.beta k i := by
  obtain ⟨P,hP,_,_,htrial,_⟩ := h.linked
  rw [unpenalized,residual,h.constraint_eq]
  apply PowellYuanMethod.affine_trial_slope
    (hf.differentiable (by norm_num) (p.iterate k)).hasGradientAt
    (q.hasFDerivAt_constraintVector (fun j => (hc j).differentiable (by norm_num) _))
    (h.subproblem hk.1).feasible (PowellYuanMethod.beta_mem_Ioc hk hi).1
    (p.phiHasDerivAtZero k i)
  intro a
  rw [htrial,smoothExactPenaltyTrialPath]
  simp only [h.match_estimate P hP]
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
  simp

omit h in
private theorem live_prefix {k : ℕ} (hk : p.Live k) :
    ¬ ∃ j, 1 ≤ j ∧ j ≤ k ∧ p.terminatedAt j := by
  rintro ⟨j,hj,hle,ht⟩
  exact hk.2 j hj hle ht

omit h in
theorem curvature_at {δ : ℝ} {k : ℕ}
    (hu : ∀ k, 1 ≤ k → ∀ v, (Matrix.toEuclideanLin
      (q.constraintGradientMatrix (p.sourceIterate k))).adjoint v = 0 →
        δ * ‖v‖^2 ≤ inner ℝ v (p.sourceHessianOperator k v))
    (hk : p.Live k) : ∀ v, adjoint (q.constraintGradientOperator (p.iterate k)) v = 0 →
        δ * ‖v‖^2 ≤ inner ℝ v (p.hessianOperator k v) := by
  have hno := live_prefix hk
  have hv := hu k hk.1
  rw [p.sourceIterate_eq_iterate_of_no_terminatedAt hno,
    p.sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt hno] at hv
  intro v he
  apply hv v
  change (q.constraintGradientOperator (p.iterate k)).toLinearMap.adjoint v = 0
  rw [adjoint_toLinearMap]
  exact he


/-- Uniform bounds on the actual matrices, the Gram left inverses and
the change of multiplier at every attempted endpoint. -/
theorem multiplier_bounds (hf : ContDiff ℝ 2 q.objective)
    (hc : ∀ i, ContDiff ℝ 2 (q.constraint i)) :
    ∃ M R L : ℝ, 0 ≤ M ∧
      ∀ k, p.Live k → ‖p.hessianOperator k‖ ≤ M ∧
        ‖(q.constraintGradientOperator (p.iterate k)).gramLeftInverse‖ ≤ R ∧
        ∀ i, i ≤ p.acceptedInnerIndex k →
          ‖estimate q (p.iterate k + p.beta k i • p.searchDirection k) -
            estimate q (p.iterate k)‖ ≤ L * (p.beta k i * ‖p.searchDirection k‖) := by
  obtain ⟨X,hx⟩ := h.x.exists_norm_le
  obtain ⟨D,hd⟩ := h.d.exists_norm_le
  obtain ⟨M,hM⟩ := h.B.exists_norm_le
  have hM0 := le_trans (norm_nonneg _) (hM _ (mem_range_self 0))
  have hD0 := le_trans (norm_nonneg _) (hd _ (mem_range_self 0))
  let S := Metric.closedBall (0 : Point n) (X+D)
  have hs : IsCompact S := isCompact_closedBall _ _
  have ha : ContDiff ℝ 1 q.constraintGradientOperator :=
    q.contDiff_constraintGradientOperator (k := 1) hc
  have hg : ContDiff ℝ 1 (gradient q.objective) := ContDiff.gradient_succ (n := 1) hf
  have hi := contDiff_gramLeftInverse ha h.injective
  have he : ContDiff ℝ 1 (estimate q) := hi.clm_apply hg
  obtain ⟨R,hR⟩ := hs.exists_bound_of_continuousOn hi.continuous.continuousOn
  obtain ⟨L,hL⟩ := he.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hs
  refine ⟨M,R,L,hM0,fun k hk => ?_⟩
  have hno := live_prefix hk
  have hu := hx _ (mem_range_self k)
  have hv := hd _ (mem_range_self k)
  have hw := hM _ (mem_range_self k)
  rw [p.sourceIterate_eq_iterate_of_no_terminatedAt hno] at hu
  rw [p.sourceSearchDirection_eq_searchDirection_of_no_terminatedAt hno] at hv
  rw [p.sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt hno] at hw
  have hu' : p.iterate k ∈ S := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hu.trans (le_add_of_nonneg_right hD0)
  refine ⟨hw,hR _ hu',fun i hi => ?_⟩
  obtain ⟨hb,hb1⟩ := PowellYuanMethod.beta_mem_Ioc hk hi
  have ht : p.iterate k + p.beta k i • p.searchDirection k ∈ S := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    exact add_le_add hu ((mul_le_of_le_one_left (norm_nonneg _) hb1).trans hv)
  simpa only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hb] using
    hL.norm_sub_le ht hu'

/-- The curvature and first-order estimates needed by the scalar slope
test follow from the problem data. -/
theorem slope_bounds (hf : ContDiff ℝ 2 q.objective)
    (hc : ∀ i, ContDiff ℝ 2 (q.constraint i)) :
    ∃ α K H : ℝ, 0 < α ∧ 0 ≤ K ∧
      (∀ k, p.Live k → α * ‖p.searchDirection k‖^2 - K * (residual p k)^2 ≤ quadratic p k) ∧
      ∀ k, p.Live k → ∀ i, i ≤ p.acceptedInnerIndex k →
        unpenalized p k i ≤ -quadratic p k + H * ‖p.searchDirection k‖ * residual p k := by
  obtain ⟨M,R,L,hM,hs⟩ := h.multiplier_bounds hf hc
  obtain ⟨δ,hδ,hu⟩ := h.curvature
  refine ⟨δ/2,(δ + M + 2*M^2/δ)*R^2,M*R+L,by positivity,by positivity,?_,?_⟩
  · intro k hk
    obtain ⟨hb,hr,_⟩ := hs k hk
    rw [residual,h.constraint_eq]
    exact (h.subproblem hk.1).quadratic_part_ge (h.injective _) hb hr hδ (curvature_at hu hk)
  · intro k hk i hi
    obtain ⟨hb,hr,hw⟩ := hs k hk
    rw [residual,h.constraint_eq]
    exact PowellYuanMethod.slope_le_of_multiplier_bound (h.subproblem hk.1) (h.injective _)
      hb hr rfl (PowellYuanMethod.beta_mem_Ioc hk hi).1 (hw i hi) (h.slope_expression hf hc hk hi)

/-- A single threshold works for every trial, independently of how small
the backtracking steplength becomes. -/
theorem threshold (hf : ContDiff ℝ 2 q.objective) (hc : ∀ i, ContDiff ℝ 2 (q.constraint i)) :
    ∃ T : ℝ, ∀ k, p.Live k → ∀ i, i ≤ p.acceptedInnerIndex k → ∀ s : ℝ, T ≤ s →
      PowellYuanMethod.slopeTest (quadratic p k) (residual p k) (unpenalized p k i) s := by
  obtain ⟨α,K,H,hα,hK,hq,ha⟩ := h.slope_bounds hf hc
  exact ⟨2*K+H^2/α,fun k hk i hi _ =>
    PowellYuanMethod.slopeTest_of_large hα hK (hq k hk) (ha k hk i hi)⟩

theorem policy {jump : ℝ} (hr : ReusePassing p jump)
    (hf : ContDiff ℝ 2 q.objective) (hc : ∀ i, ContDiff ℝ 2 (q.constraint i)) :
    ∃ T : ℝ, p.PenaltyPolicy jump T := by
  obtain ⟨α,K,H,hα,hK,hq,ha⟩ := h.slope_bounds hf hc
  exact ⟨_,p.policy_of_slope_test hr hα hK hq ha⟩

end Regular

/-- Lemma 12.7.2 and Theorem 12.7.3 with only a rule for deciding
among the penalties allowed at Step 3. -/
theorem convergence_of_reuse {jump : ℝ} (h : Regular q p) (hr : ReusePassing p jump)
    (hf : ContDiff ℝ 2 q.objective) (hc : ∀ i, ContDiff ℝ 2 (q.constraint i)) :
    (∃ K, 1 ≤ K ∧ AllTrialsStable p K) ∧
    Tendsto (fun k => ‖p.sourceSearchDirection k‖) atTop (nhds 0) ∧
    ∀ z, GeneratedCluster p z → ∃ y, q.IsKKTPoint z y := by
  obtain ⟨_,hp⟩ := h.policy hr hf hc
  have hf' := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hc' := fun i => (hc i).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  obtain ⟨hs,hd⟩ := penalty_and_direction h hp hf' hc'
  exact ⟨hs,hd,fun _ => cluster_isKKT h hp hf' hc'⟩

end AdaptivePowellYuan
