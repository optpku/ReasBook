/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Sequences
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_4_extra_1
import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_7_1
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_1_extra_4
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_6_1
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_6_2

noncomputable section

open Filter
open scoped BigOperators Matrix.Norms.L2Operator

section

variable {n m : ℕ}
variable {ρ : (Fin n → ℝ) → ℝ} [IsVectorNorm ρ]

private abbrev Point (n : ℕ) := Chapter14.Point n
private abbrev MatrixN (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

namespace GeneralizedCompositeNonsmoothTrustRegion

/-- The trust-region model `φ_k` attached to the stage data `(x_k, B_k)`. -/
def modelAt
    (problem : CompositeNonsmoothOptimizationProblem n m)
    (iterate : ℕ → Point n)
    (hessianApproximation : ℕ → MatrixN n)
    (k : ℕ) : Point n → ℝ :=
  compositeNonsmoothTrustRegionModel problem (iterate k) (hessianApproximation k)

/-- The ratio `r_k` from `(14.7.8)` formed from the current iterate, direction, and primitive
sequence `B_k`. -/
def reductionRatioAt
    (problem : CompositeNonsmoothOptimizationProblem n m)
    (iterate : ℕ → Point n)
    (hessianApproximation : ℕ → MatrixN n)
    (direction : ℕ → Point n)
    (k : ℕ) : ℝ :=
  (problem (iterate k) - problem (CompositeNonsmoothTrustRegion.trialPoint iterate direction k)) /
    (modelAt problem iterate hessianApproximation k 0 -
      modelAt problem iterate hessianApproximation k (direction k))

end GeneralizedCompositeNonsmoothTrustRegion

/-- Source-faithful modified Algorithm 14.7.1 owner for Theorem 14.7.5: the Hessian
approximation sequence `B_k` is primitive data rather than the special choice `(14.7.7)`, but
the remaining trust-region subproblem, ratio, accepted-step multiplier, and radius-update rules
still follow the Chapter 14.7 algorithm. Unlike the weaker generated owner from the failed proof
attempt, this owner also records the textbook radius cap `Δ_k ≤ Δ̄` and the algorithmic
post-stop semantics that, once the stopping test `ρ(d_k) ≤ ε` fires, the iterate, multiplier,
and trust-region-radius sequences stay constant on the tail. -/
structure GeneralizedCompositeNonsmoothTrustRegionMethod
    (n m : ℕ) (ρ : (Fin n → ℝ) → ℝ) [IsVectorNorm ρ] where
  problem : CompositeNonsmoothOptimizationProblem n m
  componentContDiff :
    ∀ i : Fin m, ContDiff ℝ 2 (fun y : Point n ↦ problem.smoothMap y i)
  initialPoint : Point n
  initialMultiplier : Point m
  initialRadius : ℝ
  epsilon : ℝ
  iterate : ℕ → Point n
  multiplier : ℕ → Point m
  hessianApproximation : ℕ → MatrixN n
  direction : ℕ → Point n
  trustRegionRadius : ℕ → ℝ
  radiusUpperBound : ℝ
  initialRadius_pos : 0 < initialRadius
  epsilon_nonneg : 0 ≤ epsilon
  iterate_one : iterate 1 = initialPoint
  multiplier_zero : multiplier 0 = initialMultiplier
  trustRegionRadius_one : trustRegionRadius 1 = initialRadius
  trustRegionRadius_le_radiusUpperBound
      {k : ℕ} (hk : 1 ≤ k) :
      trustRegionRadius k ≤ radiusUpperBound
  direction_subproblem_solution
      (k : ℕ) (hk : 1 ≤ k) :
      IsCompositeNonsmoothTrustRegionSolution
        ρ
        problem
        (iterate k)
        (hessianApproximation k)
        (trustRegionRadius k)
        (direction k)
  predictedReduction_pos
      (k : ℕ) (hk : 1 ≤ k) (hContinue : epsilon < ρ (direction k).ofLp) :
      0 <
        trustRegionPredictedReduction
          (GeneralizedCompositeNonsmoothTrustRegion.modelAt
            problem
            iterate
            hessianApproximation
            k)
          (direction k)
  trustRegionRadius_succ
      (k : ℕ) (hk : 1 ≤ k) (hContinue : epsilon < ρ (direction k).ofLp) :
      trustRegionRadius (k + 1) =
        if GeneralizedCompositeNonsmoothTrustRegion.reductionRatioAt
              problem
              iterate
              hessianApproximation
              direction
              k <
            (1 / 4 : ℝ) then
          ρ (direction k).ofLp / 4
        else if (3 / 4 : ℝ) <
              GeneralizedCompositeNonsmoothTrustRegion.reductionRatioAt
                problem
                iterate
                hessianApproximation
                direction
                k ∧
              ρ (direction k).ofLp = trustRegionRadius k then
          2 * trustRegionRadius k
        else
          trustRegionRadius k
  iterate_succ_of_positive_ratio
      (k : ℕ) (hk : 1 ≤ k) (hContinue : epsilon < ρ (direction k).ofLp)
      (hrk :
        0 <
          GeneralizedCompositeNonsmoothTrustRegion.reductionRatioAt
            problem
            iterate
            hessianApproximation
            direction
            k) :
      iterate (k + 1) = CompositeNonsmoothTrustRegion.trialPoint iterate direction k
  multiplier_of_positive_ratio
      (k : ℕ) (hk : 1 ≤ k) (hContinue : epsilon < ρ (direction k).ofLp)
      (hrk :
        0 <
          GeneralizedCompositeNonsmoothTrustRegion.reductionRatioAt
            problem
            iterate
            hessianApproximation
            direction
            k) :
      IsCompositeNonsmoothAcceptedStepMultiplier
        problem
        (iterate k) (direction k)
        (hessianApproximation k)
        ρ (trustRegionRadius k)
        (multiplier k)
  iterate_succ_of_nonpositive_ratio
      (k : ℕ) (hk : 1 ≤ k) (hContinue : epsilon < ρ (direction k).ofLp)
      (hrk :
        GeneralizedCompositeNonsmoothTrustRegion.reductionRatioAt
            problem
            iterate
            hessianApproximation
            direction
            k ≤
          0) :
      iterate (k + 1) = iterate k
  multiplier_of_nonpositive_ratio
      (k : ℕ) (hk : 1 ≤ k) (hContinue : epsilon < ρ (direction k).ofLp)
      (hrk :
        GeneralizedCompositeNonsmoothTrustRegion.reductionRatioAt
            problem
            iterate
            hessianApproximation
            direction
            k ≤
          0) :
      multiplier k = multiplier (k - 1)
  iterate_tail_eq_of_stop
      {k l : ℕ} (hk : 1 ≤ k) (hStop : ρ (direction k).ofLp ≤ epsilon) (hkl : k ≤ l) :
      iterate l = iterate k
  multiplier_tail_eq_of_stop
      {k l : ℕ} (hk : 1 ≤ k) (hStop : ρ (direction k).ofLp ≤ epsilon) (hkl : k ≤ l) :
      multiplier l = multiplier k
  trustRegionRadius_tail_eq_of_stop
      {k l : ℕ} (hk : 1 ≤ k) (hStop : ρ (direction k).ofLp ≤ epsilon) (hkl : k ≤ l) :
      trustRegionRadius l = trustRegionRadius k

private abbrev Method
    (n m : ℕ) (ρ : (Fin n → ℝ) → ℝ) [IsVectorNorm ρ] :=
  _root_.GeneralizedCompositeNonsmoothTrustRegionMethod n m ρ

namespace GeneralizedCompositeNonsmoothTrustRegionMethod

/-- Helper for Chapter14 Theorem 14.7.5: any feasible comparison step gives no larger predicted
reduction than the trust-region minimizer. -/
private lemma predictedReduction_ge_of_feasibleStep
    (problem : CompositeNonsmoothOptimizationProblem n m)
    (xk dk d : Point n) (Bk : MatrixN n) (Δk : ℝ)
    (hdk : IsCompositeNonsmoothTrustRegionSolution
      l2Norm
      problem
      xk
      Bk
      Δk
      dk)
    (hd : ‖d‖ ≤ Δk) :
    trustRegionPredictedReduction
        (compositeNonsmoothTrustRegionModel problem xk Bk)
        dk ≥
      trustRegionPredictedReduction
        (compositeNonsmoothTrustRegionModel problem xk Bk)
        d := by
  -- Unpack the subproblem solution into model minimality on the Euclidean trust-region ball.
  rcases
      (isCompositeNonsmoothTrustRegionSolution_iff l2Norm problem xk Bk Δk dk).1 hdk with
    ⟨_, hmin⟩
  have hd' : l2Norm d.ofLp ≤ Δk := by
    simpa [l2Norm, lpNorm] using hd
  have hmodel :
      compositeNonsmoothTrustRegionModel problem xk Bk dk ≤
        compositeNonsmoothTrustRegionModel problem xk Bk d :=
    hmin d hd'
  -- Re-express model minimality as monotonicity of the predicted reduction.
  simpa [ge_iff_le, trustRegionPredictedReduction_eq] using
    sub_le_sub_left hmodel (compositeNonsmoothTrustRegionModel problem xk Bk 0)

/-- Helper for Chapter14 Theorem 14.7.5: along a scaled ray, the predicted reduction is the
Section 14.6 quantity `χ` minus the quadratic model term evaluated at the unscaled direction. -/
private lemma scaledPredictedReduction_eq_chi_subQuadratic
    (problem : CompositeNonsmoothOptimizationProblem n m)
    (xk d : Point n) (Bk : MatrixN n) (α : ℝ) :
    trustRegionPredictedReduction
        (compositeNonsmoothTrustRegionModel problem xk Bk)
        (α • d) =
      compositeNonsmoothChi problem.outerFunction problem.smoothMap xk (α • d) -
        (1 / 2 : ℝ) * α ^ (2 : ℕ) * dotProduct d (Bk.mulVec d) := by
  have hquad :
      (α • d).ofLp ⬝ᵥ Bk.mulVec (α • d).ofLp =
        α ^ (2 : ℕ) * (d.ofLp ⬝ᵥ Bk.mulVec d.ofLp) := by
    -- Pull the scalar `α` out of both slots of the quadratic form.
    calc
      (α • d).ofLp ⬝ᵥ Bk.mulVec (α • d).ofLp
          = (α • d).ofLp ⬝ᵥ α • Bk.mulVec d.ofLp := by
              rw [show (α • d).ofLp = α • d.ofLp by rfl, Matrix.mulVec_smul]
      _ = α * ((α • d).ofLp ⬝ᵥ Bk.mulVec d.ofLp) := by
              rw [dotProduct_smul, smul_eq_mul]
      _ = α * (α * (d.ofLp ⬝ᵥ Bk.mulVec d.ofLp)) := by
              rw [show (α • d).ofLp = α • d.ofLp by rfl, smul_dotProduct, smul_eq_mul]
      _ = α ^ (2 : ℕ) * (d.ofLp ⬝ᵥ Bk.mulVec d.ofLp) := by
              ring
  -- Expand the trust-region model at `0` and at `α • d`, then factor the quadratic ray term.
  calc
    trustRegionPredictedReduction
        (compositeNonsmoothTrustRegionModel problem xk Bk)
        (α • d)
      = problem.outerFunction (problem.smoothMap xk) -
          (problem.outerFunction
            (problem.smoothMap xk +
                WithLp.toLp 2
                  ((compositeNonsmoothJacobianTranspose problem.smoothMap xk).transpose.mulVec
                    (α • d).ofLp)) +
            (1 / 2 : ℝ) * α ^ (2 : ℕ) * dotProduct d (Bk.mulVec d)) := by
          rw [trustRegionPredictedReduction_eq, compositeNonsmoothTrustRegionModel_apply,
            compositeNonsmoothTrustRegionModel_apply, hquad]
          simp
          ring
    _ = compositeNonsmoothChi problem.outerFunction problem.smoothMap xk (α • d) -
          (1 / 2 : ℝ) * α ^ (2 : ℕ) * dotProduct d (Bk.mulVec d) := by
          rw [compositeNonsmoothChi_apply]
          ring

/-- Helper for Chapter14 Theorem 14.7.5: the quadratic model term is bounded by the matrix
operator norm times `‖d‖²`. -/
private lemma quadraticForm_le_matrixNorm_mul_normSq
    (Bk : MatrixN n) (d : Point n) :
    dotProduct d (Bk.mulVec d) ≤ ‖Bk‖ * ‖d‖ ^ (2 : ℕ) := by
  have hinner :
      dotProduct d ((Matrix.toEuclideanLin Bk) d) = inner ℝ ((Matrix.toEuclideanLin Bk) d) d := by
    have hdot := EuclideanSpace.inner_eq_star_dotProduct ((Matrix.toEuclideanLin Bk) d) d
    rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply] at hdot
    simpa [dotProduct_comm] using hdot.symm
  have hmulVec :
      ‖(Matrix.toEuclideanLin Bk) d‖ ≤ ‖Bk‖ * ‖d‖ := by
    simpa [Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec Bk d
  -- Bound the quadratic form by Cauchy-Schwarz and the operator norm estimate.
  calc
    dotProduct d (Bk.mulVec d) = dotProduct d ((Matrix.toEuclideanLin Bk) d) := by
      rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    _ = inner ℝ ((Matrix.toEuclideanLin Bk) d) d := hinner
    _ ≤ ‖(Matrix.toEuclideanLin Bk) d‖ * ‖d‖ := real_inner_le_norm _ _
    _ ≤ (‖Bk‖ * ‖d‖) * ‖d‖ := by
          exact mul_le_mul_of_nonneg_right hmulVec (norm_nonneg _)
    _ = ‖Bk‖ * ‖d‖ ^ (2 : ℕ) := by
          rw [pow_two]
          ring

/-- Helper for Chapter14 Theorem 14.7.5: `ψ₀(x) = 0` for every base point `x`. -/
private lemma compositeNonsmoothPsi_zero
    (problem : CompositeNonsmoothOptimizationProblem n m)
    (x : Point n) :
    compositeNonsmoothPsi problem.outerFunction problem.smoothMap 0 x = 0 := by
  have hzero_mem : (0 : Point n) ∈ Metric.closedBall (0 : Point n) 0 := by
    simp
  have hmax :
      IsMaxOn
        (fun d : Point n ↦ compositeNonsmoothChi problem.outerFunction problem.smoothMap x d)
        (Metric.closedBall 0 0)
        0 := by
    refine isMaxOn_iff.mpr ?_
    intro d hd
    have hd_zero : d = 0 := by
      have hnorm_zero : ‖d‖ ≤ 0 := by
        simpa [Metric.mem_closedBall] using hd
      exact norm_le_zero_iff.mp hnorm_zero
    subst hd_zero
    simp [compositeNonsmoothChi_apply]
  -- The radius-zero ball contains only the zero step, whose `χ` value is zero.
  rw [compositeNonsmoothPsi_eq_compositeNonsmoothChi_of_isMaxOn_closedBall
    problem.outerFunction problem.smoothMap x (show 0 ≤ (0 : ℝ) by norm_num) hzero_mem hmax]
  simp [compositeNonsmoothChi_apply]

/-- Helper for Chapter14 Theorem 14.7.5: on the interval `0 ≤ Δ ≤ 1`, concavity of
`t ↦ ψ_t(x)` yields the lower bound `Δ * ψ₁(x) ≤ ψ_Δ(x)`. -/
private lemma compositeNonsmoothPsi_mul_one_le
    (problem : CompositeNonsmoothOptimizationProblem n m)
    (x : Point n)
    {Δ : ℝ}
    (hΔ_nonneg : 0 ≤ Δ)
    (hΔ_le_one : Δ ≤ 1) :
    Δ *
        compositeNonsmoothPsi
          problem.outerFunction
          problem.smoothMap
          1
          x ≤
      compositeNonsmoothPsi
        problem.outerFunction
        problem.smoothMap
        Δ
        x := by
  have hconc :=
    compositeNonsmoothPsi_concaveOn
      problem.outerFunction
      problem.smoothMap
      x
      problem.outerFunction_convex
  have hzero :
      compositeNonsmoothPsi
        problem.outerFunction
        problem.smoothMap
        0
        x = 0 :=
    compositeNonsmoothPsi_zero problem x
  have hineq :=
    hconc.2
      (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (0 : ℝ) ∈ Set.Ici 0)
      hΔ_nonneg
      (sub_nonneg.mpr hΔ_le_one)
      (by linarith : Δ + (1 - Δ) = 1)
  have hrew :
      Δ * 1 + (1 - Δ) * 0 = Δ := by ring
  -- Evaluate the concavity inequality at the convex combination `Δ = Δ * 1 + (1 - Δ) * 0`.
  have hineq' :
      Δ * compositeNonsmoothPsi problem.outerFunction problem.smoothMap 1 x +
          (1 - Δ) * compositeNonsmoothPsi problem.outerFunction problem.smoothMap 0 x ≤
        compositeNonsmoothPsi
          problem.outerFunction
          problem.smoothMap
          (Δ * 1 + (1 - Δ) * 0)
          x := by
    simpa [smul_eq_mul] using hineq
  rw [hzero, hrew, mul_zero, add_zero] at hineq'
  simpa using hineq'

/-- Helper for Chapter14 Theorem 14.7.5: every trust-region minimizer enjoys the standard
stagewise predicted-reduction lower bound in terms of `ψ_Δ(x)` and the current curvature norm.
This is the quantitative descent half of the final contradiction. -/
private lemma predictedReduction_lowerBound_viaPsi
    (problem : CompositeNonsmoothOptimizationProblem n m)
    (xk dk : Point n) (Bk : MatrixN n) (Δk : ℝ)
    (hdk : IsCompositeNonsmoothTrustRegionSolution
      l2Norm
      problem
      xk
      Bk
      Δk
      dk) :
    trustRegionPredictedReduction
        (compositeNonsmoothTrustRegionModel problem xk Bk)
        dk ≥
      if ‖Bk‖ = 0 then
        (1 / 2 : ℝ) *
          compositeNonsmoothPsi problem.outerFunction problem.smoothMap Δk xk
      else
        (1 / 2 : ℝ) *
          compositeNonsmoothPsi problem.outerFunction problem.smoothMap Δk xk *
            min (1 : ℝ)
              (compositeNonsmoothPsi problem.outerFunction problem.smoothMap Δk xk /
                (‖Bk‖ * Δk ^ 2)) := by
  let φ : Point n → ℝ := compositeNonsmoothTrustRegionModel problem xk Bk
  let ψ : ℝ := compositeNonsmoothPsi problem.outerFunction problem.smoothMap Δk xk
  let c : ℝ := ‖Bk‖ * Δk ^ (2 : ℕ)
  have hΔ_nonneg : 0 ≤ Δk := by
    -- Feasibility of the trust-region minimizer forces the radius to be nonnegative.
    rcases
        (isCompositeNonsmoothTrustRegionSolution_iff l2Norm problem xk Bk Δk dk).1 hdk with
      ⟨hfeas, _⟩
    have hnorm_nonneg : 0 ≤ l2Norm dk.ofLp := by
      simp [l2Norm, lpNorm]
    linarith
  have hψ_nonneg : 0 ≤ ψ := by
    -- Section 14.6 already packages nonnegativity of `ψ_Δ(x)` for convex `h`.
    simpa [ψ] using
      zero_le_compositeNonsmoothPsi
        problem.outerFunction
        problem.smoothMap
        xk
        hΔ_nonneg
        problem.outerFunction_convex
  rcases
      exists_isMaxOn_compositeNonsmoothChi_closedBall
        problem.outerFunction
        problem.smoothMap
        xk
        hΔ_nonneg
        problem.outerFunction_convex with
    ⟨dBar, hdBar_mem, hmax⟩
  have hdBar_norm : ‖dBar‖ ≤ Δk := by
    simpa [Metric.mem_closedBall] using hdBar_mem
  have hψ_eq :
      ψ = compositeNonsmoothChi problem.outerFunction problem.smoothMap xk dBar := by
    -- The closed-ball maximizer realizes `ψ_Δ(x)` exactly.
    simpa [ψ] using
      compositeNonsmoothPsi_eq_compositeNonsmoothChi_of_isMaxOn_closedBall
        problem.outerFunction
        problem.smoothMap
        xk
        hΔ_nonneg
        hdBar_mem
        hmax
  have hc_nonneg : 0 ≤ c := by
    -- The matrix norm and squared radius are both nonnegative.
    positivity
  have hscaled_bound :
      ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 →
        trustRegionPredictedReduction φ dk ≥
          α * ψ - (1 / 2 : ℝ) * α ^ (2 : ℕ) * c := by
    intro α hα_nonneg hα_le
    have htrial_norm : ‖α • dBar‖ ≤ Δk := by
      -- Scaling a feasible maximizer by `α ∈ [0, 1]` stays inside the trust-region ball.
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_nonneg]
      nlinarith
    have hcompare :
        trustRegionPredictedReduction φ dk ≥
          trustRegionPredictedReduction φ (α • dBar) :=
      predictedReduction_ge_of_feasibleStep problem xk dk (α • dBar) Bk Δk hdk htrial_norm
    have hchi_zero :
        compositeNonsmoothChi problem.outerFunction problem.smoothMap xk (0 : Point n) = 0 := by
      -- The zero step leaves the outer function unchanged.
      simp [compositeNonsmoothChi_apply]
    have hchi_scaled :
        α * compositeNonsmoothChi problem.outerFunction problem.smoothMap xk dBar ≤
          compositeNonsmoothChi problem.outerFunction problem.smoothMap xk (α • dBar) := by
      -- Concavity of `χ(xk, ·)` upgrades the maximizer at `dBar` to every shorter ray point.
      have hconc :
          α * compositeNonsmoothChi problem.outerFunction problem.smoothMap xk dBar +
              (1 - α) *
                compositeNonsmoothChi problem.outerFunction problem.smoothMap xk (0 : Point n) ≤
            compositeNonsmoothChi problem.outerFunction problem.smoothMap xk
              (α • dBar + (1 - α) • (0 : Point n)) := by
        simpa [smul_eq_mul] using
          (compositeNonsmoothChi_concaveOn
            problem.outerFunction
            problem.smoothMap
            xk
            problem.outerFunction_convex).2
              (by simp : dBar ∈ Set.univ)
              (by simp : (0 : Point n) ∈ Set.univ)
              hα_nonneg
              (sub_nonneg.mpr hα_le)
              (by linarith)
      simpa [hchi_zero, smul_eq_mul] using hconc
    have hquad :
        dotProduct dBar (Bk.mulVec dBar) ≤ ‖Bk‖ * ‖dBar‖ ^ (2 : ℕ) :=
      quadraticForm_le_matrixNorm_mul_normSq Bk dBar
    have hnormsq :
        ‖dBar‖ ^ (2 : ℕ) ≤ Δk ^ (2 : ℕ) := by
      nlinarith [norm_nonneg dBar, hdBar_norm, hΔ_nonneg]
    have hquad_ball :
        ‖Bk‖ * ‖dBar‖ ^ (2 : ℕ) ≤ ‖Bk‖ * Δk ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hnormsq (norm_nonneg Bk)
    have hquad_bound :
        (1 / 2 : ℝ) * α ^ (2 : ℕ) * dotProduct dBar (Bk.mulVec dBar) ≤
          (1 / 2 : ℝ) * α ^ (2 : ℕ) * c := by
      -- Replace the quadratic form by the operator norm bound and then by `Δk²`.
      calc
        (1 / 2 : ℝ) * α ^ (2 : ℕ) * dotProduct dBar (Bk.mulVec dBar)
            ≤ (1 / 2 : ℝ) * α ^ (2 : ℕ) * (‖Bk‖ * ‖dBar‖ ^ (2 : ℕ)) := by
              gcongr
        _ ≤ (1 / 2 : ℝ) * α ^ (2 : ℕ) * (‖Bk‖ * Δk ^ (2 : ℕ)) := by
              exact mul_le_mul_of_nonneg_left hquad_ball (by positivity)
        _ = (1 / 2 : ℝ) * α ^ (2 : ℕ) * c := by
              simp [c]
    -- Assemble the minimizing-step comparison, the `χ` concavity bound, and the quadratic bound.
    calc
      trustRegionPredictedReduction φ dk
          ≥ trustRegionPredictedReduction φ (α • dBar) := hcompare
      _ = compositeNonsmoothChi problem.outerFunction problem.smoothMap xk (α • dBar) -
            (1 / 2 : ℝ) * α ^ (2 : ℕ) * dotProduct dBar (Bk.mulVec dBar) := by
            simpa [φ] using
              scaledPredictedReduction_eq_chi_subQuadratic problem xk dBar Bk α
      _ ≥ α * compositeNonsmoothChi problem.outerFunction problem.smoothMap xk dBar -
            (1 / 2 : ℝ) * α ^ (2 : ℕ) * dotProduct dBar (Bk.mulVec dBar) := by
            linarith
      _ ≥ α * compositeNonsmoothChi problem.outerFunction problem.smoothMap xk dBar -
            (1 / 2 : ℝ) * α ^ (2 : ℕ) * c := by
            linarith
      _ = α * ψ - (1 / 2 : ℝ) * α ^ (2 : ℕ) * c := by
            rw [hψ_eq]
  by_cases hBk : ‖Bk‖ = 0
  · -- In the zero-curvature case, taking `α = 1` already gives the required half-`ψ` bound.
    have hα_bound :
        trustRegionPredictedReduction φ dk ≥
          (1 / 2 : ℝ) * ψ * (1 : ℝ) := by
      have hmain :
          trustRegionPredictedReduction φ dk ≥
            (1 : ℝ) * ψ - (1 / 2 : ℝ) * (1 : ℝ) ^ (2 : ℕ) * c :=
        hscaled_bound (by norm_num) (by norm_num)
      have hscalar :
          (1 : ℝ) * ψ - (1 / 2 : ℝ) * (1 : ℝ) ^ (2 : ℕ) * c ≥
            (1 / 2 : ℝ) * ψ * (1 : ℝ) := by
        have hmul : (1 : ℝ) * c ≤ ψ := by
          simp [c, hBk, hψ_nonneg]
        nlinarith
      nlinarith
    simpa [φ, ψ, hBk] using hα_bound
  · -- Otherwise choose the standard Cauchy scaling `α = min (1, ψ / (‖Bk‖ Δk²))`.
    let α : ℝ := min (1 : ℝ) (ψ / c)
    have hα_nonneg : 0 ≤ α := by
      -- Both `1` and the ratio `ψ / c` are nonnegative.
      refine le_min (by norm_num) ?_
      exact div_nonneg hψ_nonneg hc_nonneg
    have hα_le : α ≤ 1 := by
      exact min_le_left _ _
    have hαc_le : α * c ≤ ψ := by
      -- The defining minimum makes `α` small enough to satisfy the scalar side condition.
      by_cases hc0 : c = 0
      · simp [α, hc0, hψ_nonneg]
      · have hc0' : 0 ≠ c := by simpa [eq_comm] using hc0
        have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg hc0'
        exact (le_div_iff₀ hc_pos).mp (min_le_right _ _)
    have hmain :
        trustRegionPredictedReduction φ dk ≥
          α * ψ - (1 / 2 : ℝ) * α ^ (2 : ℕ) * c :=
      hscaled_bound hα_nonneg hα_le
    have hscalar :
        α * ψ - (1 / 2 : ℝ) * α ^ (2 : ℕ) * c ≥ (1 / 2 : ℝ) * ψ * α := by
      nlinarith [hαc_le]
    have hα_bound :
        trustRegionPredictedReduction φ dk ≥ (1 / 2 : ℝ) * ψ * α := by
      nlinarith
    simpa [φ, ψ, c, α, hBk] using hα_bound

/-- The recorded stage model `φ_k` built from the current iterate `x_k` and primitive matrix
`B_k`. -/
def modelFunction
    (method : Method n m ρ) (k : ℕ) : Point n → ℝ :=
  GeneralizedCompositeNonsmoothTrustRegion.modelAt
    method.problem
    method.iterate
    method.hessianApproximation
    k

/-- The trial point `x_k + d_k` used in the Step-4/Step-5 accept/reject rule. -/
def trialPointAt
    (method : Method n m ρ) (k : ℕ) : Point n :=
  CompositeNonsmoothTrustRegion.trialPoint method.iterate method.direction k

/-- The ratio `r_k` from `(14.7.8)` formed from the generalized Chapter 14.7 stage data. -/
def reductionRatioAt
    (method : Method n m ρ) (k : ℕ) : ℝ :=
  GeneralizedCompositeNonsmoothTrustRegion.reductionRatioAt
    method.problem
    method.iterate
    method.hessianApproximation
    method.direction
    k

/-- The actual reduction numerator from `(14.7.8)` at stage `k`. -/
def actualReductionAt
    (method : Method n m ρ) (k : ℕ) : ℝ :=
  method.problem (method.iterate k) - method.problem (method.trialPointAt k)

/-- The predicted reduction denominator from `(14.7.8)` at stage `k`. -/
def predictedReductionAt
    (method : Method n m ρ) (k : ℕ) : ℝ :=
  trustRegionPredictedReduction (method.modelFunction k) (method.direction k)

/-- `method.stopsAt k` is the Step-2 stopping test `ρ(d_k) ≤ ε`. -/
def stopsAt
    (method : Method n m ρ) (k : ℕ) : Prop :=
  ρ (method.direction k).ofLp ≤ method.epsilon

/-- Unfolding `method.actualReductionAt k` gives the source numerator from `(14.7.8)`. -/
theorem actualReductionAt_eq
    (method : Method n m ρ) (k : ℕ) :
    method.actualReductionAt k =
      method.problem (method.iterate k) - method.problem (method.trialPointAt k) :=
  rfl

/-- Unfolding `method.predictedReductionAt k` gives the source denominator from `(14.7.8)`. -/
theorem predictedReductionAt_eq
    (method : Method n m ρ) (k : ℕ) :
    method.predictedReductionAt k =
      trustRegionPredictedReduction (method.modelFunction k) (method.direction k) :=
  rfl

/-- Unfolding `method.modelFunction k` recovers the stage model built from `x_k` and the
primitive matrix `B_k`. -/
theorem modelFunction_eq_stageModel
    (method : Method n m ρ) (k : ℕ) :
    method.modelFunction k =
      compositeNonsmoothTrustRegionModel
        method.problem
        (method.iterate k)
        (method.hessianApproximation k) :=
  rfl

/-- Unfolding `method.trialPointAt k` gives the textbook trial point `x_k + d_k`. -/
theorem trialPointAt_eq
    (method : Method n m ρ) (k : ℕ) :
    method.trialPointAt k =
      CompositeNonsmoothTrustRegion.trialPoint method.iterate method.direction k :=
  rfl

/-- Rewriting the generalized ratio through the numerator/denominator wrappers recovers the
standard quotient shape `actualReductionAt / predictedReductionAt`. -/
theorem reductionRatioAt_eq
    (method : Method n m ρ) (k : ℕ) :
    method.reductionRatioAt k =
      method.actualReductionAt k / method.predictedReductionAt k := by
  -- Normalize the denominator once to the recorded predicted-reduction wrapper.
  rw [GeneralizedCompositeNonsmoothTrustRegionMethod.reductionRatioAt,
    GeneralizedCompositeNonsmoothTrustRegion.reductionRatioAt,
    GeneralizedCompositeNonsmoothTrustRegionMethod.actualReductionAt,
    GeneralizedCompositeNonsmoothTrustRegionMethod.predictedReductionAt,
    GeneralizedCompositeNonsmoothTrustRegionMethod.trialPointAt,
    GeneralizedCompositeNonsmoothTrustRegionMethod.modelFunction,
    trustRegionPredictedReduction_eq]

/-- Unfolding `method.stopsAt k` gives the Step-2 stopping condition `ρ(d_k) ≤ ε`. -/
theorem stopsAt_iff
    (method : Method n m ρ) (k : ℕ) :
    method.stopsAt k ↔ ρ (method.direction k).ofLp ≤ method.epsilon :=
  Iff.rfl

/-- The textbook radius cap `Δ_k ≤ Δ̄` holds at every positive stage. -/
theorem trustRegionRadius_le_radiusUpperBound_at
    (method : Method n m ρ) {k : ℕ} (hk : 1 ≤ k) :
    method.trustRegionRadius k ≤ method.radiusUpperBound :=
  method.trustRegionRadius_le_radiusUpperBound hk

/-- Once the Step-2 stopping test fires, the iterate tail stays constant. -/
theorem iterate_eq_of_stop
    (method : Method n m ρ) {k l : ℕ} (hk : 1 ≤ k)
    (hstop : method.stopsAt k) (hkl : k ≤ l) :
    method.iterate l = method.iterate k :=
  method.iterate_tail_eq_of_stop hk hstop hkl

/-- Once the Step-2 stopping test fires, the multiplier tail stays constant. -/
theorem multiplier_eq_of_stop
    (method : Method n m ρ) {k l : ℕ} (hk : 1 ≤ k)
    (hstop : method.stopsAt k) (hkl : k ≤ l) :
    method.multiplier l = method.multiplier k :=
  method.multiplier_tail_eq_of_stop hk hstop hkl

/-- Once the Step-2 stopping test fires, the trust-region-radius tail stays constant. -/
theorem trustRegionRadius_eq_of_stop
    (method : Method n m ρ) {k l : ℕ} (hk : 1 ≤ k)
    (hstop : method.stopsAt k) (hkl : k ≤ l) :
    method.trustRegionRadius l = method.trustRegionRadius k :=
  method.trustRegionRadius_tail_eq_of_stop hk hstop hkl

/-- `SatisfiesHessianApproximationCondition14712 method` is the source growth condition
`(14.7.12)` on the primitive matrix sequence `B_k`: there are nonnegative constants `c₅` and
`c₆` such that `‖B_k‖ ≤ c₅ + c₆ * ∑_{i=1}^k Δ_i` for every positive stage `k`. -/
def SatisfiesHessianApproximationCondition14712
    (method : Method n m ρ) : Prop :=
  ∃ c₅ c₆ : ℝ,
    0 ≤ c₅ ∧
      0 ≤ c₆ ∧
        ∀ ⦃k : ℕ⦄, 1 ≤ k →
          ‖method.hessianApproximation k‖ ≤
            c₅ + c₆ * Finset.sum (Finset.Icc 1 k) method.trustRegionRadius

/-- Unfolding `SatisfiesHessianApproximationCondition14712 method` gives the source condition
`(14.7.12)` on the primitive sequence `B_k`. -/
theorem satisfiesHessianApproximationCondition14712_iff
    (method : Method n m ρ) :
    SatisfiesHessianApproximationCondition14712 method ↔
      ∃ c₅ c₆ : ℝ,
        0 ≤ c₅ ∧
          0 ≤ c₆ ∧
            ∀ ⦃k : ℕ⦄, 1 ≤ k →
              ‖method.hessianApproximation k‖ ≤
                c₅ + c₆ * Finset.sum (Finset.Icc 1 k) method.trustRegionRadius :=
  Iff.rfl

/-- Helper for Chapter14 Theorem 14.7.5: a bounded generalized iterate range admits a
convergent subsequence. -/
lemma boundedIterate_hasConvergentSubsequence
    (method : Method n m l2Norm)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate)) :
    ∃ xStar : Point n, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
        Tendsto (method.iterate ∘ φ) atTop (nhds xStar) := by
  -- Extract the convergent subsequence directly from Bolzano-Weierstrass on the bounded range.
  obtain ⟨xStar, _hxStarClosure, φ, hφmono, hφTendsto⟩ :=
    tendsto_subseq_of_bounded h_bounded (fun k : ℕ ↦ ⟨k, rfl⟩)
  exact ⟨xStar, φ, hφmono, hφTendsto⟩

/-- Helper for Chapter14 Theorem 14.7.5: every recorded generalized trust-region step is
feasible for the current radius, so `‖d_k‖ ≤ Δ_k` at positive stages. -/
private lemma direction_norm_le_trustRegionRadius
    (method : Method n m l2Norm) {k : ℕ} (hk : 1 ≤ k) :
    ‖method.direction k‖ ≤ method.trustRegionRadius k := by
  rcases
      (isCompositeNonsmoothTrustRegionSolution_iff
        l2Norm
        method.problem
        (method.iterate k)
        (method.hessianApproximation k)
        (method.trustRegionRadius k)
        (method.direction k)).1
        (method.direction_subproblem_solution k hk) with
    ⟨hfeas, _⟩
  -- Unpack the trust-region feasibility condition from the stored subproblem solution.
  simpa [l2Norm, lpNorm] using hfeas

/-- Helper for Chapter14 Theorem 14.7.5: the explicit no-stop hypothesis forces the Step-2
continuation inequality `ε < ‖d_k‖` at every positive stage. -/
private lemma continueCondition_of_nostop
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {k : ℕ} (hk : 1 ≤ k) :
    method.epsilon < ‖method.direction k‖ := by
  -- Rewriting the Step-2 stopping test turns the no-stop hypothesis into a strict norm bound.
  refine lt_of_not_ge ?_
  intro hdir_le
  exact h_nostop k hk ((method.stopsAt_iff k).2 (by simpa [l2Norm, lpNorm] using hdir_le))

/-- Helper for Chapter14 Theorem 14.7.5: on the explicit no-stop branch, every positive
trust-region radius stays strictly above the stopping tolerance `ε`. -/
private lemma epsilon_lt_trustRegionRadius_of_nostop
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {k : ℕ} (hk : 1 ≤ k) :
    method.epsilon < method.trustRegionRadius k := by
  -- Compare the Step-2 strict norm lower bound with trust-region feasibility.
  exact
    lt_of_lt_of_le
      (continueCondition_of_nostop method h_nostop hk)
      (direction_norm_le_trustRegionRadius method hk)

/-- Helper for Chapter14 Theorem 14.7.5: every positive-stage trust-region radius is
nonnegative because the subproblem step norm is feasible for that radius. -/
private lemma trustRegionRadius_nonneg
    (method : Method n m l2Norm) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ method.trustRegionRadius k := by
  -- The feasible step bound `‖d_k‖ ≤ Δ_k` immediately gives `Δ_k ≥ 0`.
  exact
    le_trans
      (norm_nonneg (method.direction k))
      (direction_norm_le_trustRegionRadius method hk)

/-- Helper for Chapter14 Theorem 14.7.5: under the no-stop hypothesis, every positive stage has
strictly positive predicted reduction. -/
private lemma predictedReduction_pos_of_nostop
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {k : ℕ} (hk : 1 ≤ k) :
    0 <
      trustRegionPredictedReduction
        (method.modelFunction k)
        (method.direction k) := by
  -- The algorithm owner gives positivity once the Step-2 continuation inequality is known.
  exact
    method.predictedReduction_pos
      k
      hk
      (by
        simpa [l2Norm, lpNorm] using continueCondition_of_nostop method h_nostop hk)

/-- Helper for Chapter14 Theorem 14.7.5: boundedness of the iterate range makes the composite
objective values along that range bounded below. -/
private lemma objectiveValues_bddBelow_of_boundedIterateRange
    (method : Method n m l2Norm)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate)) :
    BddBelow (method.problem '' Set.range method.iterate) := by
  have hOuterCont : Continuous method.problem.outerFunction := by
    simpa [continuousOn_univ] using
      method.problem.outerFunction_convex.continuousOn isOpen_univ
  have hSmoothCont : Continuous method.problem.smoothMap :=
    method.problem.smoothMap_contDiff.continuous
  have hProblemCont : Continuous method.problem := by
    -- The composite objective is continuous because the outer convex function is continuous and
    -- the smooth map is `C²`.
    change Continuous (fun x ↦ method.problem.outerFunction (method.problem.smoothMap x))
    exact hOuterCont.comp hSmoothCont
  have hBddClosure :
      BddBelow (method.problem '' closure (Set.range method.iterate)) :=
    h_bounded.isCompact_closure.bddBelow_image hProblemCont.continuousOn
  -- Restrict the lower bound from the compact closure back to the actual iterate range.
  refine hBddClosure.mono ?_
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨x, subset_closure hx, rfl⟩

/-- Helper for Chapter14 Theorem 14.7.5: every closed ball around a candidate limit point
supports one uniform bound on the Jacobian norm of the smooth map `f`. -/
private lemma smoothMapFderiv_norm_bounded_onClosedBall
    (method : Method n m l2Norm) (xStar : Point n) (r : ℝ) :
    ∃ A, 0 ≤ A ∧
      ∀ x ∈ Metric.closedBall xStar r, ‖fderiv ℝ method.problem.smoothMap x‖ ≤ A := by
  have hSmoothContDiff : ContDiff ℝ 1 method.problem.smoothMap := method.problem.smoothMap_contDiff
  have hSmoothContDiffOn : ContDiffOn ℝ 1 method.problem.smoothMap Set.univ := by
    simpa using hSmoothContDiff.contDiffOn
  have hcont_univ :
      ContinuousOn (fun x : Point n ↦ fderiv ℝ method.problem.smoothMap x) Set.univ := by
    -- The global `C¹` regularity of `smoothMap` makes its derivative field continuous.
    exact hSmoothContDiffOn.continuousOn_fderiv_of_isOpen isOpen_univ le_rfl
  have hcont_ball :
      ContinuousOn
        (fun x : Point n ↦ fderiv ℝ method.problem.smoothMap x)
        (Metric.closedBall xStar r) := by
    -- Restrict the continuous derivative field to the fixed closed ball.
    exact hcont_univ.mono (by intro x hx; simp)
  rcases (isCompact_closedBall xStar r).exists_bound_of_continuousOn hcont_ball with ⟨A0, hA0⟩
  refine ⟨max A0 0, le_max_right _ _, ?_⟩
  intro x hx
  -- Replace the raw compactness bound by a nonnegative constant.
  exact (hA0 x hx).trans (le_max_left _ _)

/-- Helper for Chapter14 Theorem 14.7.5: near a cluster point, continuity of `fderiv` makes the
smooth-map linearization error arbitrarily small relative to the step norm. -/
private lemma smoothMapLinearizationError_le_eps_mul_norm_nearCluster
    (method : Method n m l2Norm)
    {xStar : Point n} {εlin : ℝ}
    (hεlin : 0 < εlin) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ Metric.closedBall xStar (ρ / 2),
        ∀ d, ‖d‖ ≤ ρ / 2 →
          ‖method.problem.smoothMap (x + d) - method.problem.smoothMap x -
              fderiv ℝ method.problem.smoothMap x d‖ ≤
            εlin * ‖d‖ := by
  have hDerivCont :
      Continuous (fun z : Point n ↦ fderiv ℝ method.problem.smoothMap z) :=
    method.problem.smoothMap_contDiff.continuous_fderiv one_ne_zero
  have hNearStar :
      ∃ s : ℝ, 0 < s ∧
        ∀ ⦃z : Point n⦄, dist z xStar < s →
          ‖fderiv ℝ method.problem.smoothMap z -
              fderiv ℝ method.problem.smoothMap xStar‖ <
            εlin / 2 := by
    have hContAt :
        ContinuousAt (fun z : Point n ↦ fderiv ℝ method.problem.smoothMap z) xStar :=
      hDerivCont.continuousAt
    rw [Metric.continuousAt_iff'] at hContAt
    rcases Metric.eventually_nhds_iff.1 (hContAt (εlin / 2) (half_pos hεlin)) with
      ⟨s, hs_pos, hs⟩
    refine ⟨s, hs_pos, ?_⟩
    intro z hz
    simpa [dist_eq_norm] using hs hz
  rcases hNearStar with ⟨s, hs_pos, hs⟩
  refine ⟨s / 2, by linarith, ?_⟩
  intro x hx d hd
  have hx_norm : dist x xStar ≤ s / 2 / 2 := by
    simpa [Metric.mem_closedBall] using hx
  have hd_quarter : ‖d‖ ≤ s / 4 := by
    linarith
  have hx_lt : dist x xStar < s := by
    linarith
  have hxDeriv :
      ‖fderiv ℝ method.problem.smoothMap x -
          fderiv ℝ method.problem.smoothMap xStar‖ <
        εlin / 2 :=
    hs hx_lt
  have hbound :
      ∀ z ∈ Metric.closedBall x ‖d‖,
        ‖fderiv ℝ method.problem.smoothMap z -
            fderiv ℝ method.problem.smoothMap x‖ ≤
          εlin := by
    intro z hz
    have hz_norm : dist z x ≤ ‖d‖ := by
      simpa [Metric.mem_closedBall] using hz
    have hz_lt : dist z xStar < s := by
      have hsum_le : dist z x + dist x xStar ≤ s / 2 := by
        nlinarith
      calc
        dist z xStar ≤ dist z x + dist x xStar := dist_triangle _ _ _
        _ ≤ s / 2 := hsum_le
        _ < s := by linarith
    have hzDeriv :
        ‖fderiv ℝ method.problem.smoothMap z -
            fderiv ℝ method.problem.smoothMap xStar‖ <
          εlin / 2 :=
      hs hz_lt
    have hxDeriv' :
        ‖fderiv ℝ method.problem.smoothMap xStar -
            fderiv ℝ method.problem.smoothMap x‖ <
          εlin / 2 := by
      simpa [norm_sub_rev] using hxDeriv
    have hsum :
        ‖fderiv ℝ method.problem.smoothMap z -
            fderiv ℝ method.problem.smoothMap xStar‖ +
            ‖fderiv ℝ method.problem.smoothMap xStar -
                fderiv ℝ method.problem.smoothMap x‖ <
          εlin := by
      linarith
    have hsplit :
        fderiv ℝ method.problem.smoothMap z - fderiv ℝ method.problem.smoothMap x =
          (fderiv ℝ method.problem.smoothMap z -
              fderiv ℝ method.problem.smoothMap xStar) +
            (fderiv ℝ method.problem.smoothMap xStar -
              fderiv ℝ method.problem.smoothMap x) := by
      abel_nf
    calc
      ‖fderiv ℝ method.problem.smoothMap z - fderiv ℝ method.problem.smoothMap x‖
          = ‖(fderiv ℝ method.problem.smoothMap z -
                fderiv ℝ method.problem.smoothMap xStar) +
              (fderiv ℝ method.problem.smoothMap xStar -
                fderiv ℝ method.problem.smoothMap x)‖ := by
              rw [hsplit]
      _ ≤ ‖fderiv ℝ method.problem.smoothMap z -
              fderiv ℝ method.problem.smoothMap xStar‖ +
            ‖fderiv ℝ method.problem.smoothMap xStar -
                fderiv ℝ method.problem.smoothMap x‖ := norm_add_le _ _
      _ ≤ εlin := le_of_lt hsum
  have hx_mem : x ∈ Metric.closedBall x ‖d‖ := by
    simp [Metric.mem_closedBall]
  have hxd_mem : x + d ∈ Metric.closedBall x ‖d‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp [sub_eq_add_neg, add_assoc]
  have hDiff :
      ∀ z ∈ Metric.closedBall x ‖d‖, DifferentiableAt ℝ method.problem.smoothMap z := by
    intro z hz
    exact method.problem.smoothMap_contDiff.differentiable (by norm_num) z
  -- Work on the whole step ball once; the mean-value bound then converts the derivative
  -- oscillation estimate into the desired linearization remainder estimate.
  have hMeanValue :=
    Convex.norm_image_sub_le_of_norm_fderiv_le'
      (f := method.problem.smoothMap)
      (C := εlin)
      (s := Metric.closedBall x ‖d‖)
      (x := x)
      (y := x + d)
      (φ := fderiv ℝ method.problem.smoothMap x)
      hDiff
      hbound
      (convex_closedBall x ‖d‖)
      hx_mem
      hxd_mem
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hMeanValue

/-- Helper for Chapter14 Theorem 14.7.5: the quadratic model term is bounded in absolute value by
the matrix operator norm times `‖d‖²`. -/
private lemma absQuadraticForm_le_matrixNorm_mul_normSq
    (Bk : MatrixN n) (d : Point n) :
    |dotProduct d (Bk.mulVec d)| ≤ ‖Bk‖ * ‖d‖ ^ (2 : ℕ) := by
  have hinner :
      dotProduct d ((Matrix.toEuclideanLin Bk) d) = inner ℝ ((Matrix.toEuclideanLin Bk) d) d := by
    have hdot := EuclideanSpace.inner_eq_star_dotProduct ((Matrix.toEuclideanLin Bk) d) d
    rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply] at hdot
    simpa [dotProduct_comm] using hdot.symm
  have hmulVec :
      ‖(Matrix.toEuclideanLin Bk) d‖ ≤ ‖Bk‖ * ‖d‖ := by
    simpa [Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec Bk d
  have hdot :
      dotProduct d (Bk.mulVec d) = dotProduct d ((Matrix.toEuclideanLin Bk) d) := by
    rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  -- Rewrite the quadratic term through the Euclidean linear map and apply Cauchy-Schwarz in
  -- absolute-value form before inserting the operator-norm estimate.
  calc
    |dotProduct d (Bk.mulVec d)| = |dotProduct d ((Matrix.toEuclideanLin Bk) d)| := by rw [hdot]
    _ = |inner ℝ ((Matrix.toEuclideanLin Bk) d) d| := by rw [hinner]
    _ ≤ ‖(Matrix.toEuclideanLin Bk) d‖ * ‖d‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖Bk‖ * ‖d‖) * ‖d‖ := by
          exact mul_le_mul_of_nonneg_right hmulVec (norm_nonneg _)
    _ = ‖Bk‖ * ‖d‖ ^ (2 : ℕ) := by
          rw [pow_two]
          ring

/-- Helper for Chapter14 Theorem 14.7.5: once the actual image and the linearized image lie in a
common outer Lipschitz ball, the actual-vs-predicted reduction gap splits into the outer
linearization error and the quadratic model term. -/
private lemma actualPredictedError_le_outerLipLinearization_plusQuadratic
    (method : Method n m l2Norm)
    {k : ℕ} {y : Point m} {r : ℝ} {K : NNReal}
    (hK : LipschitzOnWith K method.problem.outerFunction (Metric.closedBall y r))
    (hActual :
      method.problem.smoothMap (method.trialPointAt k) ∈ Metric.closedBall y r)
    (hLinear :
      method.problem.smoothMap (method.iterate k) +
          fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k) ∈
        Metric.closedBall y r) :
    |method.actualReductionAt k - method.predictedReductionAt k| ≤
      (K : ℝ) *
          ‖method.problem.smoothMap (method.trialPointAt k) -
              method.problem.smoothMap (method.iterate k) -
              fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ +
        (1 / 2 : ℝ) * ‖method.hessianApproximation k‖ * ‖method.direction k‖ ^ (2 : ℕ) := by
  let actualImage := method.problem.smoothMap (method.trialPointAt k)
  let linearImage :=
    method.problem.smoothMap (method.iterate k) +
      fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)
  have hOuterGap :
      |method.problem.outerFunction linearImage -
          method.problem.outerFunction actualImage| ≤
        (K : ℝ) * ‖actualImage - linearImage‖ := by
    have hLip_enn := hK hLinear hActual
    have hLip :
        ‖method.problem.outerFunction linearImage -
            method.problem.outerFunction actualImage‖ ≤
          (K : ℝ) * ‖linearImage - actualImage‖ := by
      have hLip_ofReal :
          ENNReal.ofReal
              ‖method.problem.outerFunction linearImage -
                  method.problem.outerFunction actualImage‖ ≤
            ENNReal.ofReal ((K : ℝ) * ‖linearImage - actualImage‖) := by
        simpa [actualImage, linearImage, edist_dist, dist_eq_norm, ENNReal.ofReal_mul, K.2] using
          hLip_enn
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hLip_ofReal
    simpa [actualImage, linearImage, norm_sub_rev, abs_sub_comm] using hLip
  have hQuadraticGap :
      |(1 / 2 : ℝ) *
          dotProduct (method.direction k)
            ((method.hessianApproximation k).mulVec (method.direction k))| ≤
        (1 / 2 : ℝ) * ‖method.hessianApproximation k‖ * ‖method.direction k‖ ^ (2 : ℕ) := by
    have hHalf_nonneg : 0 ≤ (1 / 2 : ℝ) := by norm_num
    calc
      |(1 / 2 : ℝ) *
          dotProduct (method.direction k)
            ((method.hessianApproximation k).mulVec (method.direction k))|
          = (1 / 2 : ℝ) *
              |dotProduct (method.direction k)
                  ((method.hessianApproximation k).mulVec (method.direction k))| := by
              rw [abs_mul, abs_of_nonneg hHalf_nonneg]
      _ ≤ (1 / 2 : ℝ) *
            (‖method.hessianApproximation k‖ * ‖method.direction k‖ ^ (2 : ℕ)) := by
            gcongr
            exact
              absQuadraticForm_le_matrixNorm_mul_normSq
                (method.hessianApproximation k)
                (method.direction k)
      _ = (1 / 2 : ℝ) * ‖method.hessianApproximation k‖ * ‖method.direction k‖ ^ (2 : ℕ) := by
            ring
  have hActualEq :
      method.actualReductionAt k =
        method.problem.outerFunction (method.problem.smoothMap (method.iterate k)) -
          method.problem.outerFunction actualImage := by
    rw [method.actualReductionAt_eq]
    simp [actualImage]
  have hPredEq :
      method.predictedReductionAt k =
        method.problem.outerFunction (method.problem.smoothMap (method.iterate k)) -
          method.problem.outerFunction linearImage -
            (1 / 2 : ℝ) *
              dotProduct (method.direction k)
                ((method.hessianApproximation k).mulVec (method.direction k)) := by
    rw [method.predictedReductionAt_eq, method.modelFunction_eq_stageModel]
    -- Normalize the model denominator to the same `fderiv` spelling used by the local
    -- linearization remainder estimate before comparing it with the actual reduction.
    have hPredScaled :=
      scaledPredictedReduction_eq_chi_subQuadratic
        method.problem
        (method.iterate k)
        (method.direction k)
        (method.hessianApproximation k)
        (1 : ℝ)
    rw [one_smul, compositeNonsmoothChi_eq_sub_fderiv] at hPredScaled
    simpa [linearImage] using hPredScaled
  have hGapEq :
      method.actualReductionAt k - method.predictedReductionAt k =
        (method.problem.outerFunction linearImage -
            method.problem.outerFunction actualImage) +
          (1 / 2 : ℝ) *
            dotProduct (method.direction k)
              ((method.hessianApproximation k).mulVec (method.direction k)) := by
    -- Rewrite the stage quantities exactly once so the reduction gap becomes the outer-model
    -- mismatch plus the stored quadratic term.
    rw [hActualEq, hPredEq]
    ring
  rw [hGapEq]
  calc
    |(method.problem.outerFunction linearImage - method.problem.outerFunction actualImage) +
        (1 / 2 : ℝ) *
          dotProduct (method.direction k)
            ((method.hessianApproximation k).mulVec (method.direction k))|
        ≤ |method.problem.outerFunction linearImage -
            method.problem.outerFunction actualImage| +
          |(1 / 2 : ℝ) *
              dotProduct (method.direction k)
                ((method.hessianApproximation k).mulVec (method.direction k))| := by
            exact abs_add_le _ _
    _ ≤ (K : ℝ) * ‖actualImage - linearImage‖ +
          (1 / 2 : ℝ) * ‖method.hessianApproximation k‖ * ‖method.direction k‖ ^ (2 : ℕ) := by
            gcongr
    _ = (K : ℝ) *
          ‖method.problem.smoothMap (method.trialPointAt k) -
              method.problem.smoothMap (method.iterate k) -
              fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ +
        (1 / 2 : ℝ) * ‖method.hessianApproximation k‖ * ‖method.direction k‖ ^ (2 : ℕ) := by
          simp [actualImage, linearImage, sub_eq_add_neg, add_assoc, add_comm]

/-- Helper for Chapter14 Theorem 14.7.5: a positive predicted reduction together with a
linear-in-`Δ_k` lower bound and a smaller actual-vs-predicted error already forces the ratio to
clear `1 / 4`. -/
private lemma reductionRatio_gt_quarter_of_predictedLower_and_errorBound
    (method : Method n m l2Norm)
    {k : ℕ} {η : ℝ}
    (hPredPos :
      0 < method.predictedReductionAt k)
    (hPredLower :
      (η / 2) * method.trustRegionRadius k ≤ method.predictedReductionAt k)
    (hError :
      |method.actualReductionAt k - method.predictedReductionAt k| ≤
        (η / 4) * method.trustRegionRadius k) :
    (1 / 4 : ℝ) < method.reductionRatioAt k := by
  rcases abs_le.mp hError with ⟨hErrorLower, _hErrorUpper⟩
  have hActualLower :
      method.predictedReductionAt k / 2 ≤ method.actualReductionAt k := by
    -- The denominator lower bound makes the allowed error at most half of the denominator.
    nlinarith
  have hQuarterMul :
      (1 / 4 : ℝ) * method.predictedReductionAt k <
        method.actualReductionAt k := by
    nlinarith
  have hRatioEq :
      method.reductionRatioAt k =
        method.actualReductionAt k / method.predictedReductionAt k := by
    exact method.reductionRatioAt_eq k
  -- Rewrite the ratio exactly once and compare numerators over the positive predicted reduction.
  refine lt_of_not_ge ?_
  intro hRatioLe
  have hQuarterLe :
      method.actualReductionAt k ≤
        (1 / 4 : ℝ) * method.predictedReductionAt k := by
    exact (div_le_iff₀ hPredPos).1 (by simpa [hRatioEq] using hRatioLe)
  nlinarith

/-- Helper for Chapter14 Theorem 14.7.5: once the linearization remainder is bounded by
`εlin * ‖d‖`, multiplying by the outer Lipschitz constant and using `‖d‖ ≤ Δ` turns it into the
target `(η / 8) * Δ` budget. -/
private lemma linearizationLipschitzTerm_le_etaEighth_mul_radius
    {K εlin η Δ remNorm dNorm : ℝ}
    (hK_nonneg : 0 ≤ K)
    (hεlin_nonneg : 0 ≤ εlin)
    (hRem : remNorm ≤ εlin * dNorm)
    (hD : dNorm ≤ Δ)
    (hΔ_nonneg : 0 ≤ Δ)
    (hBudget : K * εlin ≤ η / 8) :
    K * remNorm ≤ (η / 8) * Δ := by
  have hKRem : K * remNorm ≤ K * (εlin * dNorm) :=
    mul_le_mul_of_nonneg_left hRem hK_nonneg
  have hKeps_nonneg : 0 ≤ K * εlin := mul_nonneg hK_nonneg hεlin_nonneg
  have hKepsD : (K * εlin) * dNorm ≤ (K * εlin) * Δ :=
    mul_le_mul_of_nonneg_left hD hKeps_nonneg
  have hBudgetΔ : (K * εlin) * Δ ≤ (η / 8) * Δ :=
    mul_le_mul_of_nonneg_right hBudget hΔ_nonneg
  calc
    K * remNorm ≤ K * (εlin * dNorm) := hKRem
    _ = (K * εlin) * dNorm := by ring
    _ ≤ (K * εlin) * Δ := hKepsD
    _ ≤ (η / 8) * Δ := hBudgetΔ

/-- Helper for Chapter14 Theorem 14.7.5: once the Hessian budget makes `M * Δ` at most `η / 4`,
the quadratic model term contributes at most the second `(η / 8) * Δ` allowance. -/
private lemma quadraticTailTerm_le_etaEighth_mul_radius
    {M η Δ dNorm : ℝ}
    (hM_nonneg : 0 ≤ M)
    (hΔ_nonneg : 0 ≤ Δ)
    (hd_nonneg : 0 ≤ dNorm)
    (hD : dNorm ≤ Δ)
    (hBudget : M * Δ ≤ η / 4) :
    (1 / 2 : ℝ) * M * dNorm ^ (2 : ℕ) ≤ (η / 8) * Δ := by
  have hsq : dNorm ^ (2 : ℕ) ≤ Δ ^ (2 : ℕ) := by
    nlinarith
  have hQuad :
      (1 / 2 : ℝ) * M * dNorm ^ (2 : ℕ) ≤
        (1 / 2 : ℝ) * M * Δ ^ (2 : ℕ) := by
    gcongr
  have hBudget' :
      (1 / 2 : ℝ) * M * Δ ^ (2 : ℕ) ≤ (η / 8) * Δ := by
    nlinarith
  exact hQuad.trans hBudget'

/-- Helper for Chapter14 Theorem 14.7.5: if `ψ₁(x_k)` has a fixed positive lower bound and the
trust-region radius is both small and paired with a curvature bound `‖B_k‖ ≤ M`, then the
predicted reduction is bounded below linearly in the radius. -/
private lemma predictedReduction_halfEta_mul_radius_of_smallCurvature
    (problem : CompositeNonsmoothOptimizationProblem n m)
    (xk dk : Point n) (Bk : MatrixN n)
    {Δk η M : ℝ}
    (hdk : IsCompositeNonsmoothTrustRegionSolution
      l2Norm
      problem
      xk
      Bk
      Δk
      dk)
    (hΔ_nonneg : 0 ≤ Δk)
    (hΔ_le_one : Δk ≤ 1)
    (hη_le_psi1 :
      η ≤
        compositeNonsmoothPsi
          problem.outerFunction
          problem.smoothMap
          1
          xk)
    (hBk_le : ‖Bk‖ ≤ M)
    (hsmall : M * Δk ≤ η) :
    (η / 2) * Δk ≤
      trustRegionPredictedReduction
        (compositeNonsmoothTrustRegionModel problem xk Bk)
        dk := by
  have hpsiΔ_nonneg :
      0 ≤
        compositeNonsmoothPsi
          problem.outerFunction
          problem.smoothMap
          Δk
          xk := by
    exact
      zero_le_compositeNonsmoothPsi
        problem.outerFunction
        problem.smoothMap
        xk
        hΔ_nonneg
        problem.outerFunction_convex
  have hpsiΔ_lower :
      η * Δk ≤
        compositeNonsmoothPsi
          problem.outerFunction
          problem.smoothMap
          Δk
          xk := by
    have hscale :=
      compositeNonsmoothPsi_mul_one_le problem xk hΔ_nonneg hΔ_le_one
    nlinarith
  have hpred_base :=
    predictedReduction_lowerBound_viaPsi problem xk dk Bk Δk hdk
  by_cases hΔ_zero : Δk = 0
  · -- Radius zero collapses the claimed lower bound to `0 ≤ predicted reduction`.
    subst hΔ_zero
    by_cases hBk_zero : ‖Bk‖ = 0
    · rw [if_pos hBk_zero, compositeNonsmoothPsi_zero problem xk] at hpred_base
      simpa using hpred_base
    · rw [if_neg hBk_zero, compositeNonsmoothPsi_zero problem xk] at hpred_base
      simpa using hpred_base
  by_cases hBk_zero : ‖Bk‖ = 0
  · -- Zero curvature collapses the generic lower bound to the half-`ψ_Δ` estimate.
    rw [if_pos hBk_zero] at hpred_base
    nlinarith
  · -- Small curvature forces the `min` term in the generic bound to equal `1`.
    rw [if_neg hBk_zero] at hpred_base
    have hradius_sq :
        ‖Bk‖ * Δk ^ 2 ≤
          compositeNonsmoothPsi
            problem.outerFunction
            problem.smoothMap
            Δk
            xk := by
      have hstep : ‖Bk‖ * Δk ^ 2 ≤ M * Δk ^ 2 := by
        exact mul_le_mul_of_nonneg_right hBk_le (sq_nonneg Δk)
      have hsmall' : M * Δk ^ 2 ≤ η * Δk := by
        nlinarith [hsmall, hΔ_nonneg]
      exact le_trans hstep (le_trans hsmall' hpsiΔ_lower)
    have hratio_ge_one :
        1 ≤
          compositeNonsmoothPsi
            problem.outerFunction
            problem.smoothMap
            Δk
            xk /
          (‖Bk‖ * Δk ^ 2) := by
      have hBk_pos : 0 < ‖Bk‖ := by
        refine lt_of_le_of_ne (norm_nonneg Bk) ?_
        intro hzero
        exact hBk_zero hzero.symm
      have hΔ_pos : 0 < Δk := by
        refine lt_of_le_of_ne hΔ_nonneg ?_
        intro hzero
        exact hΔ_zero hzero.symm
      have hden_pos : 0 < ‖Bk‖ * Δk ^ 2 := by
        positivity
      exact (one_le_div₀ hden_pos).2 hradius_sq
    have hmin_eq :
        min (1 : ℝ)
            (compositeNonsmoothPsi
              problem.outerFunction
              problem.smoothMap
              Δk
              xk /
              (‖Bk‖ * Δk ^ 2)) = 1 := by
      exact min_eq_left hratio_ge_one
    nlinarith [hpred_base, hpsiΔ_lower, hmin_eq]

/-- Helper for Chapter14 Theorem 14.7.5: if a convergent generalized iterate subsequence tends to
a nonstationary point, then the Section 14.6 quantity `ψ₁` stays uniformly positive along a tail
of that subsequence. -/
private lemma nonstationaryTail_hasUniformPsiOneLowerBound
    (method : Method n m l2Norm)
    {xStar : Point n} {φ : ℕ → ℕ}
    (hφTendsto : Tendsto (method.iterate ∘ φ) atTop (nhds xStar))
    (h_not_stationary : ¬ IsClarkeStationaryPoint method.problem xStar) :
    ∃ η > 0,
      ∀ᶠ j in atTop,
        η ≤
          compositeNonsmoothPsi
            method.problem.outerFunction
            method.problem.smoothMap
            1
            (method.iterate (φ j)) := by
  let ψ : Point n → ℝ := fun x ↦
    compositeNonsmoothPsi
      method.problem.outerFunction
      method.problem.smoothMap
      1
      x
  have h_not_stationaryCondition :
      ¬ ∀ d : Point n, 0 ≤ method.problem.firstOrderModel xStar d := by
    intro h_model_nonneg
    apply h_not_stationary
    rw [isClarkeStationaryPoint_iff]
    exact (method.problem.stationaryCondition_iff_nonneg_firstOrderModel xStar).2 h_model_nonneg
  have hψ_ne_zero : ψ xStar ≠ 0 := by
    intro hψ_zero
    apply h_not_stationaryCondition
    intro d
    have h_nonneg_df :
        0 ≤
          compositeNonsmoothDF
            method.problem.outerFunction
            method.problem.smoothMap
            xStar
            d :=
      (compositeNonsmoothPsi_one_eq_zero_iff_stationaryCondition
        method.problem.outerFunction
        method.problem.smoothMap
        xStar
        method.problem.outerFunction_convex).1 hψ_zero d
    simpa [CompositeNonsmoothOptimizationProblem.firstOrderModel] using h_nonneg_df
  have hψ_nonneg : 0 ≤ ψ xStar := by
    simpa [ψ] using
      zero_le_compositeNonsmoothPsi
        method.problem.outerFunction
        method.problem.smoothMap
        xStar
        zero_le_one
        method.problem.outerFunction_convex
  have hψ_pos : 0 < ψ xStar := lt_of_le_of_ne hψ_nonneg hψ_ne_zero.symm
  have hψ_cont : Continuous ψ := by
    simpa [ψ] using
      continuous_compositeNonsmoothPsi
        method.problem.outerFunction
        method.problem.smoothMap
        zero_le_one
        method.problem.smoothMap_contDiff
        method.problem.outerFunction_convex
  have hψ_contAt : ContinuousAt ψ xStar := hψ_cont.continuousAt
  have hψTendsto : Tendsto (fun j : ℕ ↦ ψ (method.iterate (φ j))) atTop (nhds (ψ xStar)) :=
    hψ_contAt.tendsto.comp hφTendsto
  have hEventuallyBall :
      ∀ᶠ j in atTop, ψ (method.iterate (φ j)) ∈ Metric.ball (ψ xStar) ((ψ xStar) / 2) :=
    hψTendsto (Metric.ball_mem_nhds (ψ xStar) (half_pos hψ_pos))
  refine ⟨(ψ xStar) / 2, half_pos hψ_pos, ?_⟩
  -- Staying in the half-radius real ball keeps the subsequence values uniformly positive.
  filter_upwards [hEventuallyBall] with j hj
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hj
  linarith

/-- Helper for Chapter14 Theorem 14.7.5: if every accumulation point were nonstationary, then the
Section 14.6 quantity `ψ₁` would admit one positive lower bound on a full tail of the generalized
iterate sequence. -/
private lemma uniformPsiOneLowerBound_of_noStationaryAccumulation
    (method : Method n m l2Norm)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate))
    (h_no_stationary :
      ∀ xStar : Point n,
        HasSubsequenceTendstoTo method.iterate xStar →
          ¬ IsClarkeStationaryPoint method.problem xStar) :
    ∃ η > 0, ∃ N, ∀ k ≥ N,
      η ≤
        compositeNonsmoothPsi
          method.problem.outerFunction
          method.problem.smoothMap
          1
          (method.iterate k) := by
  let ψ : Point n → ℝ := fun x ↦
    compositeNonsmoothPsi
      method.problem.outerFunction
      method.problem.smoothMap
      1
      x
  by_contra h_no_uniform
  have hNoEventually :
      ∀ η > 0, ∀ N, ∃ k ≥ N, ψ (method.iterate k) < η := by
    intro η hη N
    by_contra hNoSmall
    have hTailLower :
        ∀ k ≥ N, η ≤ ψ (method.iterate k) := by
      intro k hk
      by_contra hlt
      exact hNoSmall ⟨k, hk, not_le.mp hlt⟩
    apply h_no_uniform
    refine ⟨η, hη, N, hTailLower⟩
  have hSmallWitness :
      ∀ n : ℕ, ∃ k ≥ n, ψ (method.iterate k) < 1 / ((n : ℝ) + 1) := by
    intro n
    exact hNoEventually (1 / ((n : ℝ) + 1)) (by positivity) n
  have hFrequentlySmall :
      ∀ n : ℕ,
        ∃ᶠ k in atTop, n ≤ k ∧ ψ (method.iterate k) < 1 / ((n : ℝ) + 1) := by
    intro n
    rw [frequently_atTop']
    intro a
    rcases hNoEventually (1 / ((n : ℝ) + 1)) (by positivity) (max n (a + 1)) with
      ⟨k, hk, hsmallk⟩
    have ha1k : a + 1 ≤ k := le_trans (le_max_right n (a + 1)) hk
    refine ⟨k, lt_of_lt_of_le (Nat.lt_succ_self a) ha1k, ?_, hsmallk⟩
    exact le_trans (le_max_left n (a + 1)) hk
  obtain ⟨φ, hφmono, hφsmall⟩ := extraction_forall_of_frequently hFrequentlySmall
  obtain ⟨xStar, _hxStarClosure, θ, hθmono, hθTendsto⟩ :=
    tendsto_subseq_of_bounded h_bounded
      (fun j : ℕ ↦ ⟨φ j, rfl⟩)
  have hSubseqTendsto :
      Tendsto (fun j : ℕ ↦ method.iterate (φ (θ j))) atTop (nhds xStar) := by
    convert hθTendsto using 1
    ext j
    rfl
  have hψ_cont : Continuous ψ := by
    simpa [ψ] using
      continuous_compositeNonsmoothPsi
        method.problem.outerFunction
        method.problem.smoothMap
        zero_le_one
        method.problem.smoothMap_contDiff
        method.problem.outerFunction_convex
  have hψLimit :
      Tendsto
        (fun j : ℕ ↦ ψ (method.iterate (φ (θ j))))
        atTop
        (nhds (ψ xStar)) :=
    hψ_cont.continuousAt.tendsto.comp hSubseqTendsto
  have hUpperTendsto :
      Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (nhds 0) := by
    simpa [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (nhds 0))
  have hψZero :
      Tendsto
        (fun j : ℕ ↦ ψ (method.iterate (φ (θ j))))
        atTop
        (nhds 0) := by
    refine
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds
        hUpperTendsto
        ?_
        ?_
    · intro j
      simpa [ψ] using
        zero_le_compositeNonsmoothPsi
          method.problem.outerFunction
          method.problem.smoothMap
          (method.iterate (φ (θ j)))
          zero_le_one
          method.problem.outerFunction_convex
    · intro j
      rcases hφsmall (θ j) with ⟨hθj, hsmallθ⟩
      have hjθ : j ≤ θ j := StrictMono.id_le hθmono j
      have hcast :
          ((j : ℝ) + 1) ≤ (θ j : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ hjθ
      have hinv :
          (1 : ℝ) / ((θ j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hcast
      exact le_trans hsmallθ.le hinv
  have hψ_eq_zero : ψ xStar = 0 :=
    tendsto_nhds_unique hψLimit hψZero
  have hStationary : IsClarkeStationaryPoint method.problem xStar := by
    -- The vanishing `ψ₁` value recovers the nonnegativity of the first-order model.
    rw [isClarkeStationaryPoint_iff]
    exact
      (method.problem.stationaryCondition_iff_nonneg_firstOrderModel xStar).2
        (fun d ↦ by
          have h_nonneg_df :
              0 ≤
                compositeNonsmoothDF
                  method.problem.outerFunction
                  method.problem.smoothMap
                  xStar
                  d :=
            (compositeNonsmoothPsi_one_eq_zero_iff_stationaryCondition
              method.problem.outerFunction
              method.problem.smoothMap
              xStar
              method.problem.outerFunction_convex).1 hψ_eq_zero d
          simpa [CompositeNonsmoothOptimizationProblem.firstOrderModel] using h_nonneg_df)
  have hHasSubseq : HasSubsequenceTendstoTo method.iterate xStar := by
    -- Compose the low-`ψ₁` subsequence with the convergent subsubsequence extracted from
    -- boundedness.
    refine ⟨φ ∘ θ, hφmono.comp hθmono, ?_⟩
    convert hSubseqTendsto using 1
    ext j
    rfl
  exact (h_no_stationary xStar hHasSubseq) hStationary

/-- Helper for Chapter14 Theorem 14.7.5: once the ratio clears `1 / 4`, the accepted generalized
stage turns one quarter of the predicted reduction into a genuine objective drop. -/
private lemma objectiveAtIterate_succ_le_of_nostop
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {k : ℕ} (hk : 1 ≤ k) :
    method.problem (method.iterate (k + 1)) ≤ method.problem (method.iterate k) := by
  have hContinue :
      method.epsilon < l2Norm (method.direction k).ofLp := by
    -- Rewrite the explicit no-stop branch into the Step-2 continuation condition.
    simpa [l2Norm, lpNorm] using continueCondition_of_nostop method h_nostop hk
  have hPredPos :
      0 <
        trustRegionPredictedReduction
          (method.modelFunction k)
          (method.direction k) :=
    predictedReduction_pos_of_nostop method h_nostop hk
  rcases lt_or_ge 0 (method.reductionRatioAt k) with hRatioPos | hRatioNonpos
  · have hIter :
        method.iterate (k + 1) = method.trialPointAt k :=
      method.iterate_succ_of_positive_ratio k hk hContinue hRatioPos
    have hRatioEq :
        method.reductionRatioAt k =
          (method.problem (method.iterate k) - method.problem (method.trialPointAt k)) /
            trustRegionPredictedReduction
              (method.modelFunction k)
              (method.direction k) := by
      rfl
    have hActualEq :
        method.problem (method.iterate k) - method.problem (method.trialPointAt k) =
          method.reductionRatioAt k *
            trustRegionPredictedReduction
              (method.modelFunction k)
              (method.direction k) := by
      rw [hRatioEq]
      field_simp [hPredPos.ne']
    -- Positive ratio and positive predicted reduction force a genuine objective decrease.
    have hActualPos :
        0 <
          method.problem (method.iterate k) - method.problem (method.trialPointAt k) := by
      nlinarith
    have hDropEq :
        method.problem (method.iterate k) - method.problem (method.iterate (k + 1)) =
          method.problem (method.iterate k) - method.problem (method.trialPointAt k) := by
      rw [hIter]
    linarith
  · have hIter :
        method.iterate (k + 1) = method.iterate k :=
      method.iterate_succ_of_nonpositive_ratio k hk hContinue hRatioNonpos
    -- Rejected stages keep the iterate fixed, so the objective value is unchanged.
    rw [hIter]

/-- Helper for Chapter14 Theorem 14.7.5: the no-stop objective trace is monotone along every
positive tail of the generalized method. -/
private lemma objectiveAtIterate_le_of_nostop
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    method.problem (method.iterate l) ≤ method.problem (method.iterate k) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction t with
  | zero =>
      simp
  | succ t iht =>
      have hkt : 1 ≤ k + t := le_trans hk (Nat.le_add_right k t)
      have hstep :=
        objectiveAtIterate_succ_le_of_nostop method h_nostop hkt
      have htail :
          method.problem (method.iterate (k + t)) ≤ method.problem (method.iterate k) :=
        iht (Nat.le_add_right k t)
      simpa [Nat.add_assoc] using le_trans hstep htail

/-- Helper for Chapter14 Theorem 14.7.5: once the ratio clears `1 / 4`, the accepted generalized
stage turns one quarter of the predicted reduction into a genuine objective drop. -/
private lemma objectiveDrop_ge_quarter_predictedReduction_of_ratio_ge_quarter
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {k : ℕ} (hk : 1 ≤ k)
    (hRatio : (1 / 4 : ℝ) ≤ method.reductionRatioAt k) :
    (1 / 4 : ℝ) *
        trustRegionPredictedReduction
          (method.modelFunction k)
          (method.direction k) ≤
      method.problem (method.iterate k) -
        method.problem (method.iterate (k + 1)) := by
  have hContinue :
      method.epsilon < l2Norm (method.direction k).ofLp := by
    -- Rewrite the no-stop branch into the Step-2 continuation inequality expected by the owner.
    simpa [l2Norm, lpNorm] using continueCondition_of_nostop method h_nostop hk
  have hPredPos :
      0 <
        trustRegionPredictedReduction
          (method.modelFunction k)
          (method.direction k) :=
    predictedReduction_pos_of_nostop method h_nostop hk
  have hRatioPos : 0 < method.reductionRatioAt k := by
    linarith
  have hRatioEq :
      method.reductionRatioAt k =
        (method.problem (method.iterate k) - method.problem (method.trialPointAt k)) /
          trustRegionPredictedReduction
            (method.modelFunction k)
            (method.direction k) := by
    rfl
  have hActualEq :
      method.problem (method.iterate k) - method.problem (method.trialPointAt k) =
        method.reductionRatioAt k *
          trustRegionPredictedReduction
            (method.modelFunction k)
            (method.direction k) := by
    rw [hRatioEq]
    field_simp [hPredPos.ne']
  have hActualLower :
      (1 / 4 : ℝ) *
          trustRegionPredictedReduction
            (method.modelFunction k)
            (method.direction k) ≤
        method.problem (method.iterate k) - method.problem (method.trialPointAt k) := by
    nlinarith
  have hIter :
      method.iterate (k + 1) = method.trialPointAt k :=
    method.iterate_succ_of_positive_ratio k hk hContinue hRatioPos
  -- Replace the accepted next iterate by the trial point and read the ratio inequality as an
  -- objective-drop bound.
  simpa [hIter] using hActualLower

/-- Helper for Chapter14 Theorem 14.7.5: on rejected generalized stages, the next trust-region
radius is at most one quarter of the current radius. -/
private lemma trustRegionRadius_succ_le_quarter_of_ratio_lt_quarter
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {k : ℕ} (hk : 1 ≤ k)
    (hRatio : method.reductionRatioAt k < (1 / 4 : ℝ)) :
    method.trustRegionRadius (k + 1) ≤ method.trustRegionRadius k / 4 := by
  have hContinue :
      method.epsilon < l2Norm (method.direction k).ofLp := by
    -- The stored radius-update rule is only available on the continuing branch.
    simpa [l2Norm, lpNorm] using continueCondition_of_nostop method h_nostop hk
  have hRatio' :
      GeneralizedCompositeNonsmoothTrustRegion.reductionRatioAt
          method.problem
          method.iterate
          method.hessianApproximation
          method.direction
          k <
        (1 / 4 : ℝ) := by
    simpa [GeneralizedCompositeNonsmoothTrustRegionMethod.reductionRatioAt] using hRatio
  rw [method.trustRegionRadius_succ k hk hContinue]
  rw [if_pos hRatio']
  -- Feasibility of the trust-region subproblem keeps the step norm below the current radius.
  have hdir : ‖method.direction k‖ ≤ method.trustRegionRadius k :=
    direction_norm_le_trustRegionRadius method hk
  simpa [l2Norm, lpNorm] using (div_le_div_of_nonneg_right hdir (by positivity : 0 ≤ (4 : ℝ)))

/-- Helper for Chapter14 Theorem 14.7.5: on large-ratio stages, the Step-3 update can enlarge the
next radius by at most a factor of `2`. -/
private lemma trustRegionRadius_succ_le_two_mul_of_ratio_ge_quarter
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {k : ℕ} (hk : 1 ≤ k)
    (hRatio : (1 / 4 : ℝ) ≤ method.reductionRatioAt k) :
    method.trustRegionRadius (k + 1) ≤ 2 * method.trustRegionRadius k := by
  have hContinue :
      method.epsilon < l2Norm (method.direction k).ofLp := by
    -- The Step-3 update rule is only available on the continuing branch.
    simpa [l2Norm, lpNorm] using continueCondition_of_nostop method h_nostop hk
  have hRadius_nonneg : 0 ≤ method.trustRegionRadius k := by
    exact
      le_trans
        (norm_nonneg (method.direction k))
        (direction_norm_le_trustRegionRadius method hk)
  have hRatio' :
      ¬ GeneralizedCompositeNonsmoothTrustRegion.reductionRatioAt
            method.problem
            method.iterate
            method.hessianApproximation
            method.direction
            k <
          (1 / 4 : ℝ) := by
    simpa [GeneralizedCompositeNonsmoothTrustRegionMethod.reductionRatioAt] using not_lt.mpr hRatio
  rw [method.trustRegionRadius_succ k hk hContinue]
  rw [if_neg hRatio']
  split_ifs with hExpand
  · -- The expanding branch is exactly the factor-`2` case from the Step-3 update.
    simp
  · -- The remaining nonexpanding branch keeps the current radius.
    nlinarith

/-- Helper for Chapter14 Theorem 14.7.5: every generalized step displacement is controlled by the
current trust-region radius, regardless of whether the stage is accepted or rejected. -/
private lemma iterateStepNorm_le_trustRegionRadius
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖method.iterate (k + 1) - method.iterate k‖ ≤ method.trustRegionRadius k := by
  have hContinue :
      method.epsilon < l2Norm (method.direction k).ofLp := by
    -- The owner exposes the step transport only on the continuing branch.
    simpa [l2Norm, lpNorm] using continueCondition_of_nostop method h_nostop hk
  rcases lt_or_ge 0 (method.reductionRatioAt k) with hRatioPos | hRatioNonpos
  · have hIter :
        method.iterate (k + 1) = method.trialPointAt k :=
      method.iterate_succ_of_positive_ratio k hk hContinue hRatioPos
    have hStepEq :
        method.iterate (k + 1) - method.iterate k = method.direction k := by
      -- Accepted stages move exactly by the trial step.
      ext i
      simp [hIter, method.trialPointAt_eq, CompositeNonsmoothTrustRegion.trialPoint]
    calc
      ‖method.iterate (k + 1) - method.iterate k‖ = ‖method.direction k‖ := by
        rw [hStepEq]
      _ ≤ method.trustRegionRadius k := direction_norm_le_trustRegionRadius method hk
  · have hIter :
        method.iterate (k + 1) = method.iterate k :=
      method.iterate_succ_of_nonpositive_ratio k hk hContinue hRatioNonpos
    -- Rejected stages keep the iterate fixed, so the step norm vanishes.
    rw [hIter]
    simpa using trustRegionRadius_nonneg method hk

/-- Helper for Chapter14 Theorem 14.7.5: a full-sequence tail lower bound on `ψ₁(x_k)`, together
with the global radius cap, upgrades to a linear lower bound for `ψ_(Δ_k)(x_k)` on positive
stages. -/
private lemma psiRadiusLowerBound_of_uniformPsiOneTail
    (method : Method n m l2Norm)
    {η : ℝ} (hη_pos : 0 < η) {N : ℕ}
    (hη_tail :
      ∀ k ≥ N,
        η ≤
          compositeNonsmoothPsi
            method.problem.outerFunction
            method.problem.smoothMap
            1
            (method.iterate k)) :
    ∃ cψ > 0, ∀ ⦃k : ℕ⦄, 1 ≤ k → N ≤ k →
      cψ * method.trustRegionRadius k ≤
        compositeNonsmoothPsi
          method.problem.outerFunction
          method.problem.smoothMap
          (method.trustRegionRadius k)
          (method.iterate k) := by
  let R : ℝ := max 1 method.radiusUpperBound
  have hR_pos : 0 < R := by
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 method.radiusUpperBound)
  refine ⟨η / R, div_pos hη_pos hR_pos, ?_⟩
  intro k hk hkN
  have hRadius_nonneg : 0 ≤ method.trustRegionRadius k := by
    exact
      le_trans
        (norm_nonneg (method.direction k))
        (direction_norm_le_trustRegionRadius method hk)
  have hRadius_le_R : method.trustRegionRadius k ≤ R := by
    exact
      le_trans
        (method.trustRegionRadius_le_radiusUpperBound_at hk)
        (le_max_right 1 method.radiusUpperBound)
  have hPsiOne :
      η ≤
        compositeNonsmoothPsi
          method.problem.outerFunction
          method.problem.smoothMap
          1
          (method.iterate k) :=
    hη_tail k hkN
  by_cases hRadius_le_one : method.trustRegionRadius k ≤ 1
  · have hScale :=
      compositeNonsmoothPsi_mul_one_le
        method.problem
        (method.iterate k)
        hRadius_nonneg
        hRadius_le_one
    have hR_ge_one : (1 : ℝ) ≤ R := le_max_left 1 method.radiusUpperBound
    have hScaleCoeff :
        (η / R) * method.trustRegionRadius k ≤ η * method.trustRegionRadius k := by
      have hηRadius_nonneg : 0 ≤ η * method.trustRegionRadius k :=
        mul_nonneg hη_pos.le hRadius_nonneg
      calc
        (η / R) * method.trustRegionRadius k
            = (η * method.trustRegionRadius k) / R := by ring
        _ ≤ η * method.trustRegionRadius k := by
              refine (div_le_iff₀ hR_pos).2 ?_
              nlinarith
    -- On the small-radius branch, Section 14.6 concavity gives the exact linear scaling.
    nlinarith [hScaleCoeff, hScale, hPsiOne]
  · have hOne_le_radius : 1 ≤ method.trustRegionRadius k :=
      le_of_not_ge hRadius_le_one
    obtain ⟨dStar, hdStar, hmax⟩ :=
      exists_isMaxOn_compositeNonsmoothChi_closedBall
        method.problem.outerFunction
        method.problem.smoothMap
        (method.iterate k)
        (show 0 ≤ (1 : ℝ) by norm_num)
        method.problem.outerFunction_convex
    have hdStar_large :
        dStar ∈ Metric.closedBall (0 : Point n) (method.trustRegionRadius k) := by
      exact Metric.closedBall_subset_closedBall hOne_le_radius hdStar
    have hPsi_mono :
        compositeNonsmoothPsi
            method.problem.outerFunction
            method.problem.smoothMap
            1
            (method.iterate k) ≤
          compositeNonsmoothPsi
            method.problem.outerFunction
            method.problem.smoothMap
            (method.trustRegionRadius k)
            (method.iterate k) := by
      rw [compositeNonsmoothPsi_eq_compositeNonsmoothChi_of_isMaxOn_closedBall
        method.problem.outerFunction
        method.problem.smoothMap
        (method.iterate k)
        (show 0 ≤ (1 : ℝ) by norm_num)
        hdStar
        hmax]
      exact
        compositeNonsmoothChi_le_compositeNonsmoothPsi_of_mem_closedBall
          method.problem.outerFunction
          method.problem.smoothMap
          (method.iterate k)
          dStar
          hdStar_large
          hRadius_nonneg
          method.problem.outerFunction_convex
    have hLargeCoeff :
        (η / R) * method.trustRegionRadius k ≤ η := by
      have hRadiusDiv_le_one :
          method.trustRegionRadius k / R ≤ 1 := by
        rw [div_le_iff₀ hR_pos]
        simpa using hRadius_le_R
      calc
        (η / R) * method.trustRegionRadius k
            = η * (method.trustRegionRadius k / R) := by ring
        _ ≤ η * 1 := by
              gcongr
        _ = η := by ring
    -- On the large-radius branch, monotonicity in the trust-region radius and `Δ_k ≤ R` recover
    -- the same linear lower bound with the radius-cap constant.
    exact le_trans hLargeCoeff (le_trans hPsiOne hPsi_mono)

/-- Helper for Chapter14 Theorem 14.7.5: the filtered radius increment keeps only the stages
whose ratio clears the textbook threshold `1 / 4`. -/
private def largeRatioRadiusIncrement
    (method : Method n m l2Norm) (k : ℕ) : ℝ :=
  if (1 / 4 : ℝ) ≤ method.reductionRatioAt k then method.trustRegionRadius k else 0

/-- Helper for Chapter14 Theorem 14.7.5: the previous filtered prefix sums the large-ratio
radii strictly before stage `k`. -/
private def largeRatioRadiusPrevPrefix
    (method : Method n m l2Norm) (k : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 1 (k - 1)) (largeRatioRadiusIncrement method)

/-- Helper for Chapter14 Theorem 14.7.5: every filtered large-ratio increment is nonnegative. -/
private lemma largeRatioRadiusIncrement_nonneg
    (method : Method n m l2Norm) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ largeRatioRadiusIncrement method k := by
  -- The filtered increment is either the current nonnegative radius or zero.
  by_cases hLarge : (1 / 4 : ℝ) ≤ method.reductionRatioAt k
  · rw [largeRatioRadiusIncrement, if_pos hLarge]
    exact trustRegionRadius_nonneg method hk
  · rw [largeRatioRadiusIncrement, if_neg hLarge]

/-- Helper for Chapter14 Theorem 14.7.5: the previous filtered prefix is a nonnegative partial
sum of nonnegative large-ratio increments. -/
private lemma largeRatioRadiusPrevPrefix_nonneg
    (method : Method n m l2Norm) (k : ℕ) :
    0 ≤ largeRatioRadiusPrevPrefix method k := by
  -- Sum nonnegativity follows termwise from the filtered-radius construction.
  refine Finset.sum_nonneg ?_
  intro i hi
  exact largeRatioRadiusIncrement_nonneg method (Finset.mem_Icc.mp hi).1

/-- Helper for Chapter14 Theorem 14.7.5: the previous filtered prefix at stage `1` is empty. -/
private lemma largeRatioRadiusPrevPrefix_one
    (method : Method n m l2Norm) :
    largeRatioRadiusPrevPrefix method 1 = 0 := by
  -- The interval `Icc 1 0` is empty.
  simp [largeRatioRadiusPrevPrefix]

/-- Helper for Chapter14 Theorem 14.7.5: the previous filtered prefix grows by the current
filtered increment when the top index advances by one. -/
private lemma largeRatioRadiusPrevPrefix_succ
    (method : Method n m l2Norm) {k : ℕ} (hk : 1 ≤ k) :
    largeRatioRadiusPrevPrefix method (k + 1) =
      largeRatioRadiusPrevPrefix method k + largeRatioRadiusIncrement method k := by
  -- This is the one-step decomposition of `∑_{i=1}^k`.
  have hk' : 1 ≤ (k - 1) + 1 := by
    omega
  simpa [largeRatioRadiusPrevPrefix, Nat.sub_add_cancel hk, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm] using
    (Finset.sum_Icc_succ_top
      hk'
      (f := largeRatioRadiusIncrement method))

/-- Helper for Chapter14 Theorem 14.7.5: the source `(14.7.25)`-`(14.7.26)` comparison is
proved by tracking both the partial-radius bound and the remaining slack against the current
radius. -/
private lemma partialRadiusPrefix_slack_controls_currentRadius
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k) :
    ∀ {k : ℕ}, 1 ≤ k →
      Finset.sum (Finset.Icc 1 k) method.trustRegionRadius ≤
        4 * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method k) ∧
      method.trustRegionRadius k ≤
        4 * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method k) -
          Finset.sum (Finset.Icc 1 k) method.trustRegionRadius := by
  intro k hk
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction t with
  | zero =>
      have hRadius_nonneg : 0 ≤ method.trustRegionRadius 1 :=
        trustRegionRadius_nonneg method (by norm_num)
      have hsumOne :
          Finset.sum (Finset.Icc 1 1) method.trustRegionRadius =
            method.trustRegionRadius 1 := by
        simp
      -- At the initial stage the filtered previous prefix is empty, so only elementary scalar
      -- inequalities remain.
      constructor
      · rw [largeRatioRadiusPrevPrefix_one]
        rw [hsumOne]
        nlinarith
      · rw [largeRatioRadiusPrevPrefix_one]
        rw [hsumOne]
        nlinarith
  | succ t iht =>
      let j : ℕ := t + 1
      have hj : 1 ≤ j := by
        simp [j]
      have hprev :=
        iht (by
          simp)
      have hsumPrev :
          Finset.sum (Finset.Icc 1 j) method.trustRegionRadius ≤
            4 * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method j) :=
        by simpa [j, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hprev.1
      have hslackPrev :
          method.trustRegionRadius j ≤
            4 * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method j) -
              Finset.sum (Finset.Icc 1 j) method.trustRegionRadius :=
        by simpa [j, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hprev.2
      have hsumSucc :
          Finset.sum (Finset.Icc 1 (j + 1)) method.trustRegionRadius =
            Finset.sum (Finset.Icc 1 j) method.trustRegionRadius +
              method.trustRegionRadius (j + 1) := by
        -- Expand the top element of the radius prefix sum exactly once.
        simpa [j, Nat.add_assoc] using
          (Finset.sum_Icc_succ_top
            (show 1 ≤ j + 1 by omega)
            (f := method.trustRegionRadius))
      have hprefixSucc :
          largeRatioRadiusPrevPrefix method (j + 1) =
            largeRatioRadiusPrevPrefix method j + largeRatioRadiusIncrement method j :=
        largeRatioRadiusPrevPrefix_succ method hj
      by_cases hLarge : (1 / 4 : ℝ) ≤ method.reductionRatioAt j
      · have hNext :
            method.trustRegionRadius (j + 1) ≤ 2 * method.trustRegionRadius j :=
          trustRegionRadius_succ_le_two_mul_of_ratio_ge_quarter
            method
            h_nostop
            hj
            hLarge
        have hRadius_nonneg_j : 0 ≤ method.trustRegionRadius j :=
          trustRegionRadius_nonneg method hj
        have hδ_eq :
            largeRatioRadiusIncrement method j = method.trustRegionRadius j := by
          unfold largeRatioRadiusIncrement
          exact if_pos hLarge
        have hprefixSuccLarge :
            largeRatioRadiusPrevPrefix method (j + 1) =
              largeRatioRadiusPrevPrefix method j + method.trustRegionRadius j := by
          rw [largeRatioRadiusPrevPrefix_succ method hj, hδ_eq]
        -- On a large-ratio stage, the new filtered increment records `Δ_j`, so the slack grows
        -- enough to dominate both the next radius and the enlarged full prefix.
        constructor
        · have hgoal :
              Finset.sum (Finset.Icc 1 (j + 1)) method.trustRegionRadius ≤
                4 * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method (j + 1)) := by
            rw [hsumSucc, hprefixSuccLarge]
            nlinarith
          simpa [j, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hgoal
        · have hgoal :
              method.trustRegionRadius (j + 1) ≤
                4 * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method (j + 1)) -
                  Finset.sum (Finset.Icc 1 (j + 1)) method.trustRegionRadius := by
            rw [hsumSucc, hprefixSuccLarge]
            nlinarith
          simpa [j, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hgoal
      · have hNext :
            method.trustRegionRadius (j + 1) ≤ method.trustRegionRadius j / 4 :=
          trustRegionRadius_succ_le_quarter_of_ratio_lt_quarter
            method
            h_nostop
            hj
            (lt_of_not_ge hLarge)
        have hRadius_nonneg_j : 0 ≤ method.trustRegionRadius j :=
          trustRegionRadius_nonneg method hj
        have hδ_zero :
            largeRatioRadiusIncrement method j = 0 := by
          unfold largeRatioRadiusIncrement
          exact if_neg hLarge
        have hprefixSuccSmall :
            largeRatioRadiusPrevPrefix method (j + 1) =
              largeRatioRadiusPrevPrefix method j := by
          rw [largeRatioRadiusPrevPrefix_succ method hj, hδ_zero]
          simp
        -- On a rejected stage, the filtered prefix stays fixed, and the current slack absorbs
        -- the quarter-radius decrease.
        constructor
        · have hgoal :
              Finset.sum (Finset.Icc 1 (j + 1)) method.trustRegionRadius ≤
                4 * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method (j + 1)) := by
            rw [hsumSucc, hprefixSuccSmall]
            nlinarith
          simpa [j, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hgoal
        · have hgoal :
              method.trustRegionRadius (j + 1) ≤
                4 * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method (j + 1)) -
                  Finset.sum (Finset.Icc 1 (j + 1)) method.trustRegionRadius := by
            rw [hsumSucc, hprefixSuccSmall]
            nlinarith
          simpa [j, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hgoal

/-- Helper for Chapter14 Theorem 14.7.5: the full radius prefix is bounded by the initial radius
plus the previous large-ratio filtered prefix, matching the source comparison
`(14.7.25)`-`(14.7.26)`. -/
private lemma partialRadiusPrefix_le_four_mul_initialPlusLargeRatioPrevPrefix
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {k : ℕ} (hk : 1 ≤ k) :
    Finset.sum (Finset.Icc 1 k) method.trustRegionRadius ≤
      4 * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method k) :=
  (partialRadiusPrefix_slack_controls_currentRadius method h_nostop hk).1

/-- Helper for Chapter14 Theorem 14.7.5: `c * min (1, c / x)` dominates the harmonic term
`c² / (c + x)` on every positive denominator. -/
private lemma positive_mul_min_one_div_lower_bound
    {c x : ℝ}
    (hc : 0 < c) (hx : 0 < x) :
    c * min (1 : ℝ) (c / x) ≥ c ^ (2 : ℕ) / (c + x) := by
  by_cases hcx : c ≤ x
  · have hdiv : c / x ≤ (1 : ℝ) := by
      field_simp [hx.ne']
      nlinarith
    rw [min_eq_right hdiv]
    have hcx' : c + x ≠ 0 := by
      linarith
    field_simp [hx.ne', hcx']
    nlinarith
  · have hxc : x ≤ c := le_of_not_ge hcx
    have hdiv : (1 : ℝ) ≤ c / x := by
      field_simp [hx.ne']
      nlinarith
    rw [min_eq_left hdiv]
    have hcx' : c + x ≠ 0 := by
      linarith
    field_simp [hcx']
    nlinarith

/-- Helper for Chapter14 Theorem 14.7.5: the telescoping sum of objective drops over an interval
is the difference between the initial and final objective values. -/
private lemma objectiveDrop_telescope
    (u : ℕ → ℝ) {N k : ℕ} (hNk : N ≤ k) :
    Finset.sum (Finset.Icc N k) (fun i ↦ u i - u (i + 1)) =
      u N - u (k + 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hNk
  induction t with
  | zero =>
      simp
  | succ t iht =>
      have hNt : N ≤ N + t := Nat.le_add_right N t
      have hsumSucc :
          Finset.sum (Finset.Icc N (N + t + 1)) (fun i ↦ u i - u (i + 1)) =
            Finset.sum (Finset.Icc N (N + t)) (fun i ↦ u i - u (i + 1)) +
              (u (N + t + 1) - u (N + t + 2)) := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          (Finset.sum_Icc_succ_top
            (show N ≤ N + t + 1 by omega)
            (f := fun i ↦ u i - u (i + 1)))
      -- Peel off the top interval endpoint and apply the induction hypothesis to the remaining
      -- telescoping block.
      have hgoal :
          Finset.sum (Finset.Icc N (N + t + 1)) (fun i ↦ u i - u (i + 1)) =
            u N - u (N + t + 2) := by
        rw [hsumSucc, iht hNt]
        ring
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hgoal

/-- Helper for Chapter14 Theorem 14.7.5: nonnegative positive-stage summands make the
`Finset.Icc 1 k` prefix sums monotone in `k`. -/
private lemma prefixSumIcc_mono_of_nonneg
    (u : ℕ → ℝ)
    (hu_nonneg : ∀ {k : ℕ}, 1 ≤ k → 0 ≤ u k) :
    Monotone (fun k ↦ Finset.sum (Finset.Icc 1 k) u) := by
  refine monotone_nat_of_le_succ ?_
  intro k
  cases k with
  | zero =>
      simpa using hu_nonneg (by norm_num : 1 ≤ 1)
  | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hsplit :
          Finset.sum (Finset.Icc 1 (k + 1 + 1)) u =
            Finset.sum (Finset.Icc 1 (k + 1)) u + u (k + 1 + 1) := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          (Finset.sum_Icc_succ_top (show 1 ≤ k + 1 + 1 by omega) (f := u))
      -- Peel the new positive top summand off the prefix.
      rw [hsplit]
      exact le_add_of_nonneg_right (hu_nonneg (by omega))

/-- Helper for Chapter14 Theorem 14.7.5: every positive interval sum is the difference of the
two surrounding positive prefix sums. -/
private lemma sumIcc_eq_prefixSub
    (u : ℕ → ℝ)
    {N k : ℕ} (hN : 1 ≤ N) (hNk : N ≤ k) :
    Finset.sum (Finset.Icc N k) u =
      Finset.sum (Finset.Icc 1 k) u -
        Finset.sum (Finset.Icc 1 (N - 1)) u := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hNk
  induction t with
  | zero =>
      have hsplit :
          Finset.sum (Finset.Icc 1 N) u =
            Finset.sum (Finset.Icc 1 (N - 1)) u + u N := by
        simpa [Nat.sub_add_cancel hN] using
          (Finset.sum_Icc_succ_top
            (show 1 ≤ (N - 1) + 1 by simpa [Nat.sub_add_cancel hN] using hN)
            (f := u))
      -- The base case is the last increment of the positive prefix.
      simp
      linarith
  | succ t iht =>
      have htail :
          Finset.sum (Finset.Icc N (N + t + 1)) u =
            Finset.sum (Finset.Icc N (N + t)) u + u (N + t + 1) := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          (Finset.sum_Icc_succ_top
            (show N ≤ N + t + 1 by omega)
            (f := u))
      have hprefix :
          Finset.sum (Finset.Icc 1 (N + t + 1)) u =
            Finset.sum (Finset.Icc 1 (N + t)) u + u (N + t + 1) := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          (Finset.sum_Icc_succ_top
            (show 1 ≤ N + t + 1 by omega)
            (f := u))
      -- Peel the common top summand from the tail interval and the full prefix.
      have hgoal :
          Finset.sum (Finset.Icc N (N + t + 1)) u =
            Finset.sum (Finset.Icc 1 (N + t + 1)) u -
              Finset.sum (Finset.Icc 1 (N - 1)) u := by
        rw [htail, hprefix, iht (show N ≤ N + t by exact Nat.le_add_right N t)]
        ring
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hgoal

/-- Helper for Chapter14 Theorem 14.7.5: a nonnegative positive-stage sequence with uniformly
bounded positive prefix sums has arbitrarily small positive tails. -/
private lemma tailSum_le_of_boundedPrefix
    (u : ℕ → ℝ)
    {C ε : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hC : ∀ {k : ℕ}, 1 ≤ k → Finset.sum (Finset.Icc 1 k) u ≤ C)
    (hε_pos : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {k : ℕ}, N ≤ k →
      Finset.sum (Finset.Icc N k) u ≤ ε := by
  let S : ℕ → ℝ := fun k ↦ Finset.sum (Finset.Icc 1 k) u
  have hBdd : BddAbove (Set.range S) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero =>
        simpa [S] using hC_nonneg
    | succ k =>
        exact hC (by omega)
  have hRangeNonempty : (Set.range S).Nonempty := Set.range_nonempty S
  have hNearSup :
      sSup (Set.range S) - ε < sSup (Set.range S) := by
    linarith
  rcases
      exists_lt_of_lt_csSup
        (s := Set.range S)
        hRangeNonempty
        hNearSup with
    ⟨y, ⟨N0, rfl⟩, hN0⟩
  refine ⟨N0 + 1, by omega, ?_⟩
  intro k hk
  have hSk_le : S k ≤ sSup (Set.range S) := by
    exact le_csSup hBdd (Set.mem_range_self k)
  have hTail_lt : S k - S N0 < ε := by
    linarith
  have hTail_eq :
      Finset.sum (Finset.Icc (N0 + 1) k) u = S k - S N0 := by
    simpa [S] using
      sumIcc_eq_prefixSub
        u
        (N := N0 + 1)
        (k := k)
        (by omega)
        hk
  -- Start the tail one step after the near-sup prefix so every later positive tail is small.
  rw [hTail_eq]
  exact le_of_lt hTail_lt

/-- Helper for Chapter14 Theorem 14.7.5: once the filtered prefix starts at a positive stage,
advancing to a later stage adds exactly the filtered increments along that tail. -/
private lemma largeRatioRadiusPrevPrefix_tail
    (method : Method n m l2Norm)
    {N k : ℕ} (hN : 1 ≤ N) (hNk : N ≤ k) :
    largeRatioRadiusPrevPrefix method (k + 1) =
      largeRatioRadiusPrevPrefix method N +
        Finset.sum (Finset.Icc N k) (largeRatioRadiusIncrement method) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hNk
  induction t with
  | zero =>
      -- The one-step successor formula is the base case of the tail decomposition.
      rw [largeRatioRadiusPrevPrefix_succ method hN]
      simp
  | succ t iht =>
      let j : ℕ := N + t
      have hj : 1 ≤ j := by
        dsimp [j]
        exact le_trans hN (Nat.le_add_right N t)
      have hsumSucc :
          Finset.sum (Finset.Icc N (j + 1)) (largeRatioRadiusIncrement method) =
            Finset.sum (Finset.Icc N j) (largeRatioRadiusIncrement method) +
              largeRatioRadiusIncrement method (j + 1) := by
        simpa [j, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          (Finset.sum_Icc_succ_top
            (show N ≤ j + 1 by
              dsimp [j]
              omega)
            (f := largeRatioRadiusIncrement method))
      -- Add the new top filtered increment on both sides.
      have hgoal :
          largeRatioRadiusPrevPrefix method (j + 1 + 1) =
            largeRatioRadiusPrevPrefix method N +
              Finset.sum (Finset.Icc N (j + 1)) (largeRatioRadiusIncrement method) := by
        rw [largeRatioRadiusPrevPrefix_succ method (show 1 ≤ j + 1 by
          dsimp [j]
          omega)]
        rw [iht (show N ≤ j by
          dsimp [j]
          omega), hsumSucc]
        ring
      simpa [j, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hgoal

/-- Helper for Chapter14 Theorem 14.7.5: the previous filtered prefix is monotone along positive
stages because each new summand is nonnegative. -/
private lemma largeRatioRadiusPrevPrefix_mono
    (method : Method n m l2Norm)
    {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    largeRatioRadiusPrevPrefix method k ≤ largeRatioRadiusPrevPrefix method l := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction t with
  | zero =>
      simp
  | succ t iht =>
      let j : ℕ := k + t
      have hj : 1 ≤ j := by
        dsimp [j]
        exact le_trans hk (Nat.le_add_right k t)
      have hsucc :
          largeRatioRadiusPrevPrefix method (j + 1) =
            largeRatioRadiusPrevPrefix method j + largeRatioRadiusIncrement method j :=
        largeRatioRadiusPrevPrefix_succ method hj
      have hstep :
          largeRatioRadiusPrevPrefix method j ≤ largeRatioRadiusPrevPrefix method (j + 1) := by
        rw [hsucc]
        exact le_add_of_nonneg_right (largeRatioRadiusIncrement_nonneg method hj)
      -- Chain the inductive monotonicity with the new nonnegative increment.
      have hgoal :
          largeRatioRadiusPrevPrefix method k ≤
            largeRatioRadiusPrevPrefix method (j + 1) := by
        exact le_trans (iht (show k ≤ j by
          dsimp [j]
          omega)) hstep
      simpa [j, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hgoal

/-- Helper for Chapter14 Theorem 14.7.5: one logarithmic increment step converts the affine
previous-prefix growth `A ↦ A + δ` into the weighted reciprocal term used in the source proof.
-/
private lemma largeRatioPrevPrefix_logIncrement_le
    {a b A δ : ℝ}
    (ha_pos : 0 < a)
    (hb_nonneg : 0 ≤ b)
    (hA_nonneg : 0 ≤ A)
    (hδ_nonneg : 0 ≤ δ) :
    Real.log (a + b * (A + δ)) - Real.log (a + b * A) ≤
      b * δ / (a + b * A) := by
  let y : ℝ := b * δ / (a + b * A)
  have hden_pos : 0 < a + b * A := by
    positivity
  have hnum_pos : 0 < a + b * (A + δ) := by
    positivity
  have hy_nonneg : 0 ≤ y := by
    dsimp [y]
    positivity
  have hquot :
      (a + b * (A + δ)) / (a + b * A) = 1 + y := by
    dsimp [y]
    field_simp [hden_pos.ne']
    ring
  have hlog_one :
      Real.log (1 + y) ≤ y := by
    have hOnePos : 0 < 1 + y := by
      linarith
    simpa [sub_eq_add_neg] using Real.log_le_sub_one_of_pos hOnePos
  calc
    Real.log (a + b * (A + δ)) - Real.log (a + b * A)
        = Real.log ((a + b * (A + δ)) / (a + b * A)) := by
            rw [Real.log_div hnum_pos.ne' hden_pos.ne']
    _ = Real.log (1 + y) := by rw [hquot]
    _ ≤ y := hlog_one
    _ = b * δ / (a + b * A) := by rfl

/-- Helper for Chapter14 Theorem 14.7.5: on a stage whose ratio clears `1 / 4`, the source
`(14.7.21)` denominator normalization rewrites the accepted objective drop in terms of the
previous filtered radius prefix. -/
private lemma largeRatioStage_objectiveDrop_lowerBound_prevPrefix
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {cψ c₅ c₆ : ℝ}
    (hcψ_pos : 0 < cψ)
    (hc₅_nonneg : 0 ≤ c₅)
    (hc₆_nonneg : 0 ≤ c₆)
    (h_growth :
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        ‖method.hessianApproximation k‖ ≤
          c₅ + c₆ * Finset.sum (Finset.Icc 1 k) method.trustRegionRadius)
    {k : ℕ} (hk : 1 ≤ k)
    (hPsi :
      cψ * method.trustRegionRadius k ≤
        compositeNonsmoothPsi
          method.problem.outerFunction
          method.problem.smoothMap
          (method.trustRegionRadius k)
          (method.iterate k))
    (hRatio : (1 / 4 : ℝ) ≤ method.reductionRatioAt k) :
    (cψ ^ 2 / 8) * method.trustRegionRadius k /
        (cψ + method.radiusUpperBound *
          (c₅ + 4 * c₆ * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method k))) ≤
      method.problem (method.iterate k) - method.problem (method.iterate (k + 1)) := by
  let Δ : ℝ := method.trustRegionRadius k
  let ψΔ : ℝ :=
    compositeNonsmoothPsi
      method.problem.outerFunction
      method.problem.smoothMap
      Δ
      (method.iterate k)
  let Bnorm : ℝ := ‖method.hessianApproximation k‖
  let den : ℝ :=
    cψ + method.radiusUpperBound *
      (c₅ + 4 * c₆ * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method k))
  have hΔ_nonneg : 0 ≤ Δ := by
    simpa [Δ] using trustRegionRadius_nonneg method hk
  have hΔ_pos : 0 < Δ := by
    exact
      lt_of_le_of_lt
        method.epsilon_nonneg
        (by simpa [Δ] using epsilon_lt_trustRegionRadius_of_nostop method h_nostop hk)
  have hRadiusUpper_pos : 0 < method.radiusUpperBound := by
    have hUpperAtOne :=
      method.trustRegionRadius_le_radiusUpperBound_at (k := 1) (by norm_num)
    rw [method.trustRegionRadius_one] at hUpperAtOne
    exact lt_of_lt_of_le method.initialRadius_pos hUpperAtOne
  have hRadiusUpper_nonneg : 0 ≤ method.radiusUpperBound := hRadiusUpper_pos.le
  have hRadiusOne_nonneg : 0 ≤ method.trustRegionRadius 1 := by
    simpa [method.trustRegionRadius_one] using method.initialRadius_pos.le
  have hA_nonneg : 0 ≤ largeRatioRadiusPrevPrefix method k :=
    largeRatioRadiusPrevPrefix_nonneg method k
  have hden_pos : 0 < den := by
    dsimp [den]
    positivity
  have hBk_prefix :
      Bnorm ≤ c₅ + 4 * c₆ * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method k) :=
    by
      have hprefix :=
        partialRadiusPrefix_le_four_mul_initialPlusLargeRatioPrevPrefix method h_nostop hk
      have hbase := h_growth hk
      dsimp [Bnorm]
      nlinarith
  have hBkΔ_bound :
      Bnorm * Δ ≤ method.radiusUpperBound *
        (c₅ + 4 * c₆ * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method k)) := by
    -- First bound `‖B_k‖` by the source growth condition and then use the radius cap `Δ_k ≤ Δ̄`.
    calc
      Bnorm * Δ ≤ Bnorm * method.radiusUpperBound := by
        gcongr
        simpa [Δ] using method.trustRegionRadius_le_radiusUpperBound_at hk
      _ ≤
          (c₅ + 4 * c₆ * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method k)) *
            method.radiusUpperBound := by
            gcongr
      _ = method.radiusUpperBound *
            (c₅ + 4 * c₆ * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method k)) := by
            ring
  have hPredBase :=
    predictedReduction_lowerBound_viaPsi
      method.problem
      (method.iterate k)
      (method.direction k)
      (method.hessianApproximation k)
      Δ
      (method.direction_subproblem_solution k hk)
  have hPredBase' :
      trustRegionPredictedReduction
          (method.modelFunction k)
          (method.direction k) ≥
        if Bnorm = 0 then
          (1 / 2 : ℝ) * ψΔ
        else
          (1 / 2 : ℝ) * ψΔ * min (1 : ℝ) (ψΔ / (Bnorm * Δ ^ (2 : ℕ))) := by
    simpa [GeneralizedCompositeNonsmoothTrustRegionMethod.modelFunction,
      GeneralizedCompositeNonsmoothTrustRegion.modelAt, Δ, ψΔ, Bnorm] using hPredBase
  have hDropQuarter :
      (1 / 4 : ℝ) *
          trustRegionPredictedReduction
            (method.modelFunction k)
            (method.direction k) ≤
        method.problem (method.iterate k) -
          method.problem (method.iterate (k + 1)) :=
    objectiveDrop_ge_quarter_predictedReduction_of_ratio_ge_quarter
      method
      h_nostop
      hk
      hRatio
  have hPsi_nonneg : 0 ≤ ψΔ := by
    dsimp [ψΔ, Δ]
    exact
      zero_le_compositeNonsmoothPsi
        method.problem.outerFunction
        method.problem.smoothMap
        (method.iterate k)
        hΔ_nonneg
        method.problem.outerFunction_convex
  by_cases hBk0 : Bnorm = 0
  · have hPredZero :
        (1 / 2 : ℝ) * ψΔ ≤
          trustRegionPredictedReduction
            (method.modelFunction k)
            (method.direction k) := by
      simpa [hBk0] using hPredBase'
    have hPsiDrop :
        (cψ / 8) * Δ ≤
          method.problem (method.iterate k) -
            method.problem (method.iterate (k + 1)) := by
      have hQuarterPred :
          (1 / 8 : ℝ) * ψΔ ≤
            method.problem (method.iterate k) -
              method.problem (method.iterate (k + 1)) := by
        have hQuarterPred' :
            (1 / 8 : ℝ) * ψΔ ≤
              (1 / 4 : ℝ) *
                trustRegionPredictedReduction
                  (method.modelFunction k)
                  (method.direction k) := by
          nlinarith
        exact le_trans hQuarterPred' hDropQuarter
      have hPsiCoeff :
          (cψ / 8) * Δ ≤ (1 / 8 : ℝ) * ψΔ := by
        nlinarith
      exact le_trans hPsiCoeff hQuarterPred
    have hden_ge_cψ : cψ ≤ den := by
      dsimp [den]
      nlinarith
    have hDenTransport :
        (cψ ^ 2 / 8) * Δ / den ≤ (cψ / 8) * Δ := by
      have hCoeff_nonneg : 0 ≤ (cψ / 8) * Δ := by positivity
      have hRatioLeOne : cψ / den ≤ 1 := by
        have hscaled : cψ ≤ 1 * den := by simpa using hden_ge_cψ
        exact (div_le_iff₀ hden_pos).2 hscaled
      calc
        (cψ ^ 2 / 8) * Δ / den = ((cψ / 8) * Δ) * (cψ / den) := by
          field_simp [hden_pos.ne']
        _ ≤ ((cψ / 8) * Δ) * 1 := by
              gcongr
        _ = (cψ / 8) * Δ := by ring
    exact le_trans hDenTransport hPsiDrop
  · have hBk_ne : 0 ≠ Bnorm := by
      intro hzero
      exact hBk0 hzero.symm
    have hBk_pos : 0 < Bnorm := lt_of_le_of_ne (by positivity) hBk_ne
    have hBkΔ_pos : 0 < Bnorm * Δ := by
      positivity
    have hPredNonzero :
        (1 / 2 : ℝ) * ψΔ *
            min (1 : ℝ) (ψΔ / (Bnorm * Δ ^ (2 : ℕ))) ≤
          trustRegionPredictedReduction
            (method.modelFunction k)
            (method.direction k) := by
      simpa [hBk0] using hPredBase'
    have hPsiRatio :
        cψ / (Bnorm * Δ) ≤ ψΔ / (Bnorm * Δ ^ (2 : ℕ)) := by
      have hratioBase :
          (cψ * Δ) / (Bnorm * Δ ^ (2 : ℕ)) ≤
            ψΔ / (Bnorm * Δ ^ (2 : ℕ)) := by
        have hden_nonneg : 0 ≤ Bnorm * Δ ^ (2 : ℕ) := by positivity
        exact div_le_div_of_nonneg_right (by simpa [Δ, ψΔ] using hPsi) hden_nonneg
      have hcancel :
          cψ / (Bnorm * Δ) = (cψ * Δ) / (Bnorm * Δ ^ (2 : ℕ)) := by
        field_simp [pow_two, hBk_ne, hΔ_pos.ne']
      rw [hcancel]
      exact hratioBase
    have hMinMono :
        min (1 : ℝ) (cψ / (Bnorm * Δ)) ≤
          min (1 : ℝ) (ψΔ / (Bnorm * Δ ^ (2 : ℕ))) :=
      min_le_min le_rfl hPsiRatio
    have hMinLeft_nonneg :
        0 ≤ min (1 : ℝ) (cψ / (Bnorm * Δ)) := by
      have hRatio_nonneg : 0 ≤ cψ / (Bnorm * Δ) := by positivity
      exact le_min (by norm_num) hRatio_nonneg
    have hMinRight_nonneg :
        0 ≤ min (1 : ℝ) (ψΔ / (Bnorm * Δ ^ (2 : ℕ))) := by
      have hRatio_nonneg : 0 ≤ ψΔ / (Bnorm * Δ ^ (2 : ℕ)) := by positivity
      exact le_min (by norm_num) hRatio_nonneg
    have hScaledMin :
        cψ * Δ * min (1 : ℝ) (cψ / (Bnorm * Δ)) ≤
          ψΔ * min (1 : ℝ) (ψΔ / (Bnorm * Δ ^ (2 : ℕ))) := by
      have hPsiScaled : cψ * Δ ≤ ψΔ := by
        simpa [Δ, ψΔ] using hPsi
      exact mul_le_mul hPsiScaled hMinMono hMinLeft_nonneg hPsi_nonneg
    have hHarmonicCore :
        (cψ ^ 2 / 8) * Δ / (cψ + Bnorm * Δ) ≤
          (1 / 8 : ℝ) * (cψ * Δ * min (1 : ℝ) (cψ / (Bnorm * Δ))) := by
      have hMinLower :=
        positive_mul_min_one_div_lower_bound (c := cψ) (x := Bnorm * Δ) hcψ_pos hBkΔ_pos
      have hscale_nonneg : 0 ≤ Δ / 8 := by positivity
      have hscaled :
          (Δ / 8) * (cψ ^ (2 : ℕ) / (cψ + Bnorm * Δ)) ≤
            (Δ / 8) * (cψ * min (1 : ℝ) (cψ / (Bnorm * Δ))) := by
        exact mul_le_mul_of_nonneg_left hMinLower hscale_nonneg
      simpa [pow_two, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        using hscaled
    have hDenLower : cψ + Bnorm * Δ ≤ den := by
      dsimp [den]
      nlinarith [hBkΔ_bound]
    have hDenTransport :
        (cψ ^ 2 / 8) * Δ / den ≤
          (cψ ^ 2 / 8) * Δ / (cψ + Bnorm * Δ) := by
      have hnum_nonneg : 0 ≤ (cψ ^ 2 / 8) * Δ := by positivity
      have hcx_pos : 0 < cψ + Bnorm * Δ := by positivity
      exact div_le_div_of_nonneg_left hnum_nonneg hcx_pos hDenLower
    have hScaledPred :
        (1 / 8 : ℝ) *
            (ψΔ * min (1 : ℝ) (ψΔ / (Bnorm * Δ ^ (2 : ℕ)))) ≤
          method.problem (method.iterate k) -
            method.problem (method.iterate (k + 1)) := by
      have hQuarterPred :
          (1 / 8 : ℝ) *
              (ψΔ * min (1 : ℝ) (ψΔ / (Bnorm * Δ ^ (2 : ℕ)))) ≤
            (1 / 4 : ℝ) *
              trustRegionPredictedReduction
                (method.modelFunction k)
                (method.direction k) := by
        nlinarith
      exact le_trans hQuarterPred hDropQuarter
    have hScaledPsi :
        (1 / 8 : ℝ) * (cψ * Δ * min (1 : ℝ) (cψ / (Bnorm * Δ))) ≤
          (1 / 8 : ℝ) *
            (ψΔ * min (1 : ℝ) (ψΔ / (Bnorm * Δ ^ (2 : ℕ)))) := by
      gcongr
    exact le_trans hDenTransport <|
      le_trans hHarmonicCore <|
        le_trans hScaledPsi hScaledPred

/-- Helper for Chapter14 Theorem 14.7.5: summing the source `(14.7.24)`-style weighted
large-ratio drops telescopes against one objective lower bound. -/
private lemma largeRatioWeightedPrevPrefixSum_bounded
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {cψ c₅ c₆ L : ℝ}
    (hcψ_pos : 0 < cψ)
    (hc₅_nonneg : 0 ≤ c₅)
    (hc₆_nonneg : 0 ≤ c₆)
    (h_growth :
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        ‖method.hessianApproximation k‖ ≤
          c₅ + c₆ * Finset.sum (Finset.Icc 1 k) method.trustRegionRadius)
    (hLower : ∀ j : ℕ, L ≤ method.problem (method.iterate j))
    {N : ℕ} (hN : 1 ≤ N)
    (hPsiTail :
      ∀ ⦃k : ℕ⦄, N ≤ k →
        cψ * method.trustRegionRadius k ≤
          compositeNonsmoothPsi
            method.problem.outerFunction
            method.problem.smoothMap
            (method.trustRegionRadius k)
            (method.iterate k)) :
    ∀ {k : ℕ}, N ≤ k →
      Finset.sum (Finset.Icc N k) (fun i ↦
          largeRatioRadiusIncrement method i /
            (cψ + method.radiusUpperBound *
              (c₅ + 4 * c₆ *
                (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method i)))) ≤
        (method.problem (method.iterate N) - L) / (cψ ^ 2 / 8) := by
  intro k hNk
  let C : ℝ := cψ ^ 2 / 8
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  have hTerm :
      ∀ i ∈ Finset.Icc N k,
        C *
            (largeRatioRadiusIncrement method i /
              (cψ + method.radiusUpperBound *
                (c₅ + 4 * c₆ *
                  (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method i)))) ≤
          method.problem (method.iterate i) -
            method.problem (method.iterate (i + 1)) := by
    intro i hi
    have hiN : N ≤ i := (Finset.mem_Icc.mp hi).1
    have hi1 : 1 ≤ i := le_trans hN hiN
    by_cases hLarge : (1 / 4 : ℝ) ≤ method.reductionRatioAt i
    · have hδ_eq :
          largeRatioRadiusIncrement method i = method.trustRegionRadius i := by
        unfold largeRatioRadiusIncrement
        rw [if_pos hLarge]
      -- On large-ratio stages, the weighted term is exactly the accepted-stage lower bound.
      simpa [C, hδ_eq, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        largeRatioStage_objectiveDrop_lowerBound_prevPrefix
          method
          h_nostop
          hcψ_pos
          hc₅_nonneg
          hc₆_nonneg
          h_growth
          hi1
          (hPsiTail hiN)
          hLarge
    · have hδ_zero :
          largeRatioRadiusIncrement method i = 0 := by
        unfold largeRatioRadiusIncrement
        rw [if_neg hLarge]
      have hDrop_nonneg :
          0 ≤ method.problem (method.iterate i) -
            method.problem (method.iterate (i + 1)) := by
        have hmono := objectiveAtIterate_succ_le_of_nostop method h_nostop hi1
        linarith
      -- On the complementary stages, the filtered increment vanishes and the objective drop
      -- stays nonnegative.
      simpa [C, hδ_zero] using hDrop_nonneg
  have hWeighted :
      C *
          Finset.sum (Finset.Icc N k) (fun i ↦
            largeRatioRadiusIncrement method i /
              (cψ + method.radiusUpperBound *
                (c₅ + 4 * c₆ *
                  (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method i)))) ≤
        method.problem (method.iterate N) -
          method.problem (method.iterate (k + 1)) := by
    calc
      C *
          Finset.sum (Finset.Icc N k) (fun i ↦
            largeRatioRadiusIncrement method i /
              (cψ + method.radiusUpperBound *
                (c₅ + 4 * c₆ *
                  (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method i))))
          =
          Finset.sum (Finset.Icc N k) (fun i ↦
            C *
              (largeRatioRadiusIncrement method i /
                (cψ + method.radiusUpperBound *
                  (c₅ + 4 * c₆ *
                    (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method i))))) := by
            rw [Finset.mul_sum]
      _ ≤
          Finset.sum (Finset.Icc N k) (fun i ↦
            method.problem (method.iterate i) -
              method.problem (method.iterate (i + 1))) := by
            exact Finset.sum_le_sum hTerm
      _ = method.problem (method.iterate N) -
            method.problem (method.iterate (k + 1)) := by
            simpa using objectiveDrop_telescope (fun t ↦ method.problem (method.iterate t)) hNk
  have hWeighted' :
      Finset.sum (Finset.Icc N k) (fun i ↦
          largeRatioRadiusIncrement method i /
            (cψ + method.radiusUpperBound *
              (c₅ + 4 * c₆ *
                (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method i)))) *
        C ≤
        method.problem (method.iterate N) - L := by
    have hLowerTail : L ≤ method.problem (method.iterate (k + 1)) := hLower (k + 1)
    have hWeightedLower :
        method.problem (method.iterate N) -
            method.problem (method.iterate (k + 1)) ≤
          method.problem (method.iterate N) - L := by
      linarith
    exact le_trans (by simpa [mul_comm] using hWeighted) hWeightedLower
  -- Divide by the positive scalar coefficient once after the objective telescope is complete.
  exact (le_div_iff₀ hC_pos).2 hWeighted'

/-- Helper for Chapter14 Theorem 14.7.5: once the affine denominator is frozen as
`a + b * A_k`, the one-step logarithmic control telescopes along every weighted tail with
positive slope `b`. -/
private lemma largeRatioPrevPrefix_logTelescope_of_weightedSum_pos
    (method : Method n m l2Norm)
    {a b W : ℝ} {N k : ℕ}
    (ha_pos : 0 < a)
    (hb_pos : 0 < b)
    (hN : 1 ≤ N)
    (hWeighted :
      ∀ {l : ℕ}, N ≤ l →
        Finset.sum (Finset.Icc N l) (fun i ↦
            largeRatioRadiusIncrement method i /
              (a + b * largeRatioRadiusPrevPrefix method i)) ≤ W)
    (hk : N ≤ k) :
    Real.log (a + b * largeRatioRadiusPrevPrefix method (k + 1)) ≤
      Real.log (a + b * largeRatioRadiusPrevPrefix method N) + b * W := by
  let u : ℕ → ℝ := fun j ↦ Real.log (a + b * largeRatioRadiusPrevPrefix method j)
  have hb_nonneg : 0 ≤ b := hb_pos.le
  have hStep :
      ∀ i ∈ Finset.Icc N k,
        u (i + 1) - u i ≤
          b *
            (largeRatioRadiusIncrement method i /
              (a + b * largeRatioRadiusPrevPrefix method i)) := by
    intro i hi
    have hi1 : 1 ≤ i := le_trans hN (Finset.mem_Icc.mp hi).1
    -- Rewrite the filtered-prefix successor once, then apply the one-step logarithmic bound.
    simpa [u, largeRatioRadiusPrevPrefix_succ method hi1, div_eq_mul_inv, mul_add, add_assoc,
      add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
      largeRatioPrevPrefix_logIncrement_le
        (a := a)
        (b := b)
        (A := largeRatioRadiusPrevPrefix method i)
        (δ := largeRatioRadiusIncrement method i)
        ha_pos
        hb_nonneg
        (largeRatioRadiusPrevPrefix_nonneg method i)
        (largeRatioRadiusIncrement_nonneg method hi1)
  have hWeightedScaled :
      Finset.sum (Finset.Icc N k) (fun i ↦
          b *
            (largeRatioRadiusIncrement method i /
              (a + b * largeRatioRadiusPrevPrefix method i))) ≤
        b * W := by
    -- Scale the already-bounded weighted tail by the nonnegative slope `b`.
    calc
      Finset.sum (Finset.Icc N k) (fun i ↦
          b *
            (largeRatioRadiusIncrement method i /
              (a + b * largeRatioRadiusPrevPrefix method i)))
          = b *
              Finset.sum (Finset.Icc N k) (fun i ↦
                largeRatioRadiusIncrement method i /
                  (a + b * largeRatioRadiusPrevPrefix method i)) := by
              rw [Finset.mul_sum]
      _ ≤ b * W := by
            exact mul_le_mul_of_nonneg_left (hWeighted hk) hb_nonneg
  have hTel :
      Finset.sum (Finset.Icc N k) (fun i ↦ u (i + 1) - u i) = u (k + 1) - u N := by
    -- Telescope the logarithmic increment sum in the forward direction.
    simpa [u, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      objectiveDrop_telescope (fun j ↦ -u j) hk
  have hDiffLe : u (k + 1) - u N ≤ b * W := by
    rw [← hTel]
    exact le_trans (Finset.sum_le_sum hStep) hWeightedScaled
  linarith

/-- Helper for Chapter14 Theorem 14.7.5: the weighted source estimate `(14.7.24)` yields one
global bound on the previous large-ratio filtered prefix. The constant-denominator branch
`b = 0` is handled directly, while the positive branch uses the logarithmic telescope. -/
private lemma largeRatioPrevPrefix_bounded_of_weightedSum
    (method : Method n m l2Norm)
    {a b W : ℝ} {N : ℕ}
    (ha_pos : 0 < a)
    (hb_nonneg : 0 ≤ b)
    (hN : 1 ≤ N)
    (hWeighted :
      ∀ {k : ℕ}, N ≤ k →
        Finset.sum (Finset.Icc N k) (fun i ↦
            largeRatioRadiusIncrement method i /
              (a + b * largeRatioRadiusPrevPrefix method i)) ≤ W) :
    ∃ Amax : ℝ, ∀ k, largeRatioRadiusPrevPrefix method k ≤ Amax := by
  let AN : ℝ := largeRatioRadiusPrevPrefix method N
  by_cases hb0 : b = 0
  · let tailBound : ℝ := AN + a * W
    refine ⟨max AN tailBound, ?_⟩
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have hAN_nonneg : 0 ≤ AN := by
        dsimp [AN]
        exact largeRatioRadiusPrevPrefix_nonneg method N
      -- The initial filtered prefix is empty, hence dominated by the early-index bound `A_N`.
      simpa [largeRatioRadiusPrevPrefix] using le_trans hAN_nonneg (le_max_left AN tailBound)
    · have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
      by_cases hkN : k ≤ N
      · -- Early indices are dominated by monotonicity up to the anchor stage `N`.
        exact le_trans
          (largeRatioRadiusPrevPrefix_mono method hk1 hkN)
          (le_max_left AN tailBound)
      · have hNk : N < k := lt_of_not_ge hkN
        have hkPred : N ≤ k - 1 := by
          omega
        have hSumEq :
            a *
                Finset.sum (Finset.Icc N (k - 1)) (fun i ↦
                  largeRatioRadiusIncrement method i /
                    (a + b * largeRatioRadiusPrevPrefix method i)) =
              Finset.sum (Finset.Icc N (k - 1)) (largeRatioRadiusIncrement method) := by
          -- In the constant-denominator branch, clear the factor `a` only once.
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          calc
            a *
                (largeRatioRadiusIncrement method i /
                  (a + b * largeRatioRadiusPrevPrefix method i))
                = a * (largeRatioRadiusIncrement method i / a) := by
                    simp [hb0]
            _ = largeRatioRadiusIncrement method i := by
                  field_simp [ha_pos.ne']
        have hSumLe :
            Finset.sum (Finset.Icc N (k - 1)) (largeRatioRadiusIncrement method) ≤ a * W := by
          have hScaledLe :
              a *
                  Finset.sum (Finset.Icc N (k - 1)) (fun i ↦
                    largeRatioRadiusIncrement method i /
                      (a + b * largeRatioRadiusPrevPrefix method i)) ≤
                a * W := by
            exact mul_le_mul_of_nonneg_left (hWeighted hkPred) ha_pos.le
          simpa [hSumEq] using hScaledLe
        have hTail :
            largeRatioRadiusPrevPrefix method k ≤ tailBound := by
          -- Rewrite the tail prefix as `A_N` plus the filtered increments on `[N, k - 1]`.
          have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
          have htailEq :
              largeRatioRadiusPrevPrefix method k =
                largeRatioRadiusPrevPrefix method N +
                  Finset.sum (Finset.Icc N (k - 1)) (largeRatioRadiusIncrement method) := by
            simpa [hk_eq] using
              largeRatioRadiusPrevPrefix_tail method hN hkPred
          rw [htailEq]
          dsimp [tailBound, AN]
          linarith
        exact le_trans hTail (le_max_right AN tailBound)
  · have hb_pos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
    let tailBound : ℝ :=
      (Real.exp (Real.log (a + b * AN) + b * W) - a) / b
    refine ⟨max AN tailBound, ?_⟩
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have hAN_nonneg : 0 ≤ AN := by
        dsimp [AN]
        exact largeRatioRadiusPrevPrefix_nonneg method N
      -- The empty initial prefix is again absorbed by the early-index anchor `A_N`.
      simpa [largeRatioRadiusPrevPrefix] using le_trans hAN_nonneg (le_max_left AN tailBound)
    · have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
      by_cases hkN : k ≤ N
      · -- Early indices use only monotonicity up to `N`.
        exact le_trans
          (largeRatioRadiusPrevPrefix_mono method hk1 hkN)
          (le_max_left AN tailBound)
      · have hNk : N < k := lt_of_not_ge hkN
        have hkPred : N ≤ k - 1 := by
          omega
        have hLog :
            Real.log (a + b * largeRatioRadiusPrevPrefix method k) ≤
              Real.log (a + b * AN) + b * W := by
          have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
          simpa [AN, hk_eq] using
            largeRatioPrevPrefix_logTelescope_of_weightedSum_pos
              method
              ha_pos
              hb_pos
              hN
              hWeighted
              hkPred
        have hAffPos :
            0 < a + b * largeRatioRadiusPrevPrefix method k := by
          have hPrefix_nonneg : 0 ≤ largeRatioRadiusPrevPrefix method k :=
            largeRatioRadiusPrevPrefix_nonneg method k
          positivity
        have hExpLe :
            a + b * largeRatioRadiusPrevPrefix method k ≤
              Real.exp (Real.log (a + b * AN) + b * W) := by
          -- Exponentiate the telescoped logarithmic inequality on the positive affine domain.
          simpa [Real.exp_log hAffPos] using Real.exp_le_exp.mpr hLog
        have hTail :
            largeRatioRadiusPrevPrefix method k ≤ tailBound := by
          dsimp [tailBound]
          exact (le_div_iff₀ hb_pos).2 (by linarith)
        exact le_trans hTail (le_max_right AN tailBound)

/-- Helper for Chapter14 Theorem 14.7.5: once the previous filtered prefix is uniformly bounded,
the source growth condition `(14.7.12)` yields one global bound on `‖B_k‖`. -/
private lemma hessianApproximationNorm_bounded_of_largeRatioPrevPrefix_bounded
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {c₅ c₆ Amax : ℝ}
    (hc₆_nonneg : 0 ≤ c₆)
    (hGrowth :
      ∀ ⦃k : ℕ⦄, 1 ≤ k →
        ‖method.hessianApproximation k‖ ≤
          c₅ + c₆ * Finset.sum (Finset.Icc 1 k) method.trustRegionRadius)
    (hAmax : ∀ k, largeRatioRadiusPrevPrefix method k ≤ Amax) :
    ∃ M : ℝ, ∀ k, 1 ≤ k → ‖method.hessianApproximation k‖ ≤ M := by
  have hAmax_nonneg : 0 ≤ Amax := by
    exact le_trans (largeRatioRadiusPrevPrefix_nonneg method 0) (hAmax 0)
  let M : ℝ := c₅ + 4 * c₆ * (method.trustRegionRadius 1 + Amax)
  refine ⟨M, ?_⟩
  intro k hk
  have hRadiusOne_nonneg : 0 ≤ method.trustRegionRadius 1 := by
    simpa [method.trustRegionRadius_one] using method.initialRadius_pos.le
  have hPrefix :
      Finset.sum (Finset.Icc 1 k) method.trustRegionRadius ≤
        4 * (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method k) :=
    partialRadiusPrefix_le_four_mul_initialPlusLargeRatioPrevPrefix method h_nostop hk
  have hBase := hGrowth hk
  have hBound :
      ‖method.hessianApproximation k‖ ≤
        c₅ + 4 * c₆ * (method.trustRegionRadius 1 + Amax) := by
    -- Substitute the filtered-prefix control back into the source growth condition `(14.7.12)`.
    nlinarith [hBase, hPrefix, hAmax k, hRadiusOne_nonneg, hAmax_nonneg, hc₆_nonneg]
  simpa [M] using hBound

/-- Helper for Chapter14 Theorem 14.7.5: shrinking a positive radius threshold once more lets us
keep it below an ambient small-radius regime, below `1`, and inside the linear curvature budget
used by the local ratio estimate. -/
private lemma exists_workingRadiusThreshold
    {η M δ : ℝ}
    (hη_pos : 0 < η)
    (hM_nonneg : 0 ≤ M)
    (hδ_pos : 0 < δ) :
    ∃ δw : ℝ, 0 < δw ∧ δw ≤ δ ∧ δw ≤ 1 ∧ M * δw ≤ η / 2 := by
  let R : ℝ := max M 1
  let δw : ℝ := min δ (min 1 (η / (2 * R)))
  have hR_pos : 0 < R := by
    dsimp [R]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBudget_pos : 0 < η / (2 * R) := by
    positivity
  refine ⟨δw, ?_, ?_, ?_, ?_⟩
  · -- The working threshold is the minimum of three positive scales.
    dsimp [δw]
    exact lt_min hδ_pos (lt_min zero_lt_one hBudget_pos)
  · -- The first min-factor keeps the threshold inside the supplied small-radius regime.
    dsimp [δw]
    exact min_le_left _ _
  · -- The second min-factor keeps the threshold in the unit-radius branch.
    dsimp [δw]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  · have hδw_le_budget : δw ≤ η / (2 * R) := by
      dsimp [δw]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hM_le_R : M ≤ R := by
      dsimp [R]
      exact le_max_left _ _
    have hM_div_R_le_one : M / R ≤ 1 := by
      rw [div_le_iff₀ hR_pos]
      simpa using hM_le_R
    have hEtaHalf_nonneg : 0 ≤ η / 2 := by
      linarith
    -- The curvature-budget branch was chosen precisely so that multiplying by `M` still stays
    -- below `η / 2`.
    calc
      M * δw ≤ M * (η / (2 * R)) := by
        exact mul_le_mul_of_nonneg_left hδw_le_budget hM_nonneg
      _ = (η / 2) * (M / R) := by
            field_simp [hR_pos.ne']
      _ ≤ (η / 2) * 1 := by
            gcongr
      _ = η / 2 := by ring

/-- Helper for Chapter14 Theorem 14.7.5: every positive subsequence slot lands on a positive
stage index. -/
private lemma one_le_subseqIndex
    {φ : ℕ → ℕ}
    (hφmono : StrictMono φ)
    {j : ℕ}
    (hj : 1 ≤ j) :
    1 ≤ φ j := by
  -- Strict monotonicity moves every positive subsequence slot strictly beyond `φ 0`.
  have hφ_pos : 0 < φ j := by
    exact lt_of_le_of_lt (Nat.zero_le _) (hφmono (Nat.succ_le_iff.mp hj))
  exact Nat.succ_le_of_lt hφ_pos

/-- Helper for Chapter14 Theorem 14.7.5: the subsequence tail lower bound `η ≤ ψ₁(x_(φ j))`
forces one genuine closed-ball neighborhood of `xStar` on which `ψ₁` stays uniformly positive. -/
private lemma exists_closedBall_psiOne_lowerBound_of_tail
    (method : Method n m l2Norm)
    {xStar : Point n} {φ : ℕ → ℕ} {η : ℝ}
    (hφTendsto : Tendsto (method.iterate ∘ φ) atTop (nhds xStar))
    (hη_pos : 0 < η)
    (hη_tail :
      ∀ᶠ j in atTop,
        η ≤
          compositeNonsmoothPsi
            method.problem.outerFunction
            method.problem.smoothMap
            1
            (method.iterate (φ j))) :
    ∃ r > 0,
      ∀ x ∈ Metric.closedBall xStar r,
        η / 2 ≤
          compositeNonsmoothPsi
            method.problem.outerFunction
            method.problem.smoothMap
            1
            x := by
  let ψ : Point n → ℝ := fun x ↦
    compositeNonsmoothPsi
      method.problem.outerFunction
      method.problem.smoothMap
      1
      x
  have hψ_cont : Continuous ψ := by
    simpa [ψ] using
      continuous_compositeNonsmoothPsi
        method.problem.outerFunction
        method.problem.smoothMap
        zero_le_one
        method.problem.smoothMap_contDiff
        method.problem.outerFunction_convex
  have hψTendsto :
      Tendsto (fun j : ℕ ↦ ψ (method.iterate (φ j))) atTop (nhds (ψ xStar)) :=
    hψ_cont.continuousAt.tendsto.comp hφTendsto
  have hψ_star_ge_eta : η ≤ ψ xStar := by
    by_contra hlt
    let ε : ℝ := (η - ψ xStar) / 2
    have hε_pos : 0 < ε := by
      dsimp [ε]
      linarith
    have hEventuallyBall :
        ∀ᶠ j in atTop, ψ (method.iterate (φ j)) ∈ Metric.ball (ψ xStar) ε :=
      hψTendsto (Metric.ball_mem_nhds _ hε_pos)
    rcases Filter.eventually_atTop.1 (hEventuallyBall.and hη_tail) with ⟨N, hN⟩
    rcases hN N le_rfl with ⟨hNBall, hNEta⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hNBall
    have hUpper : ψ (method.iterate (φ N)) < η := by
      dsimp [ε] at hNBall
      linarith
    linarith
  have hGap_pos : 0 < ψ xStar - η / 2 := by
    linarith
  have hNear :
      ψ ⁻¹' Metric.ball (ψ xStar) (ψ xStar - η / 2) ∈ nhds xStar :=
    hψ_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hGap_pos)
  rcases Metric.mem_nhds_iff.mp hNear with ⟨r0, hr0_pos, hr0_ball⟩
  refine ⟨r0 / 2, half_pos hr0_pos, ?_⟩
  intro x hx
  have hxBall : x ∈ Metric.ball xStar r0 := by
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    linarith [hx, hr0_pos]
  have hψBall : ψ x ∈ Metric.ball (ψ xStar) (ψ xStar - η / 2) :=
    hr0_ball hxBall
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hψBall
  dsimp [ψ] at hψBall ⊢
  linarith

/-- Helper for Chapter14 Theorem 14.7.5: on a convergent generalized iterate subsequence near a
nonstationary cluster point, sufficiently small trust-region radii force the reduction ratio to
exceed `1 / 4`. -/
private lemma smallRadiusRatio_gt_quarter_of_boundedHessianTail
    (method : Method n m l2Norm)
    {xStar : Point n} {φ : ℕ → ℕ} {η M : ℝ}
    (hφmono : StrictMono φ)
    (hφTendsto : Tendsto (method.iterate ∘ φ) atTop (nhds xStar))
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (hη_pos : 0 < η)
    (hη_tail :
      ∀ᶠ j in atTop,
        η ≤
          compositeNonsmoothPsi
            method.problem.outerFunction
            method.problem.smoothMap
            1
            (method.iterate (φ j)))
    (hTailHalfBall :
      ∀ᶠ j in atTop, method.iterate (φ j) ∈ Metric.closedBall xStar (1 / 2 : ℝ))
    (hM_nonneg : 0 ≤ M)
    (hHessianBound :
      ∀ {k : ℕ}, 1 ≤ k → ‖method.hessianApproximation k‖ ≤ M) :
    ∃ δ > 0, ∃ N : ℕ,
      ∀ j ≥ N,
        method.trustRegionRadius (φ j) ≤ δ →
          (1 / 4 : ℝ) < method.reductionRatioAt (φ j) := by
  let yStar := method.problem.smoothMap xStar
  have hOuterLocal :
      LocallyLipschitzAt method.problem.outerFunction yStar :=
    convexOn_univ_locallyLipschitzAt
      method.problem.outerFunction
      yStar
      method.problem.outerFunction_convex
  rcases locallyLipschitzAt_iff.mp hOuterLocal with ⟨εOuter, hεOuter, K, hK⟩
  have hK_nonneg : 0 ≤ (K : ℝ) := K.2
  let εlin : ℝ := η / (8 * ((K : ℝ) + 1))
  have hεlin_pos : 0 < εlin := by
    have hden_pos : 0 < 8 * ((K : ℝ) + 1) := by positivity
    positivity
  have hεlin_nonneg : 0 ≤ εlin := hεlin_pos.le
  have hLinBudget : (K : ℝ) * εlin ≤ η / 8 := by
    have hK_le : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
    have hKmul :
        (K : ℝ) * εlin ≤ ((K : ℝ) + 1) * εlin :=
      mul_le_mul_of_nonneg_right hK_le hεlin_nonneg
    have hK1_ne : (K : ℝ) + 1 ≠ 0 := by linarith
    calc
      (K : ℝ) * εlin ≤ ((K : ℝ) + 1) * εlin := hKmul
      _ = η / 8 := by
            dsimp [εlin]
            field_simp [hK1_ne]
  rcases
      smoothMapLinearizationError_le_eps_mul_norm_nearCluster
        method
        (xStar := xStar)
        (εlin := εlin)
        hεlin_pos with
    ⟨ρ, hρ_pos, hRemainderBall⟩
  rcases smoothMapFderiv_norm_bounded_onClosedBall method xStar (1 : ℝ) with
    ⟨A, hA_nonneg, hA⟩
  have hSmoothContAt : ContinuousAt method.problem.smoothMap xStar := by
    simpa using method.problem.smoothMap_contDiff.contDiffAt.continuousAt
  have hImageTendsto :
      Tendsto
        (fun j : ℕ ↦ method.problem.smoothMap (method.iterate (φ j)))
        atTop
        (nhds yStar) :=
    hSmoothContAt.tendsto.comp hφTendsto
  have hImageTail :
      ∀ᶠ j in atTop,
        method.problem.smoothMap (method.iterate (φ j)) ∈
          Metric.ball yStar (εOuter / 2) :=
    hImageTendsto (Metric.ball_mem_nhds _ (half_pos hεOuter))
  have hTailRho :
      ∀ᶠ j in atTop,
        method.iterate (φ j) ∈ Metric.closedBall xStar (ρ / 2) := by
    exact hφTendsto (Metric.closedBall_mem_nhds xStar (half_pos hρ_pos))
  rcases Filter.eventually_atTop.1 hη_tail with ⟨Nη, hNη⟩
  rcases Filter.eventually_atTop.1 hTailHalfBall with ⟨Nhalf, hNhalf⟩
  rcases Filter.eventually_atTop.1 hImageTail with ⟨Nimg, hNimg⟩
  rcases Filter.eventually_atTop.1 hTailRho with ⟨Nρ, hNρ⟩
  let scaleBudget : ℝ := εOuter / (4 * (εlin + A + 1))
  have hScaleBudget_pos : 0 < scaleBudget := by
    dsimp [scaleBudget]
    positivity
  let curvatureBudget : ℝ := η / (4 * (M + 1))
  have hCurvatureBudget_pos : 0 < curvatureBudget := by
    dsimp [curvatureBudget]
    positivity
  let δ : ℝ := min (ρ / 2) (min 1 (min scaleBudget curvatureBudget))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    refine lt_min (half_pos hρ_pos) ?_
    refine lt_min zero_lt_one ?_
    exact lt_min hScaleBudget_pos hCurvatureBudget_pos
  refine ⟨δ, hδ_pos, max (max (max Nη Nhalf) (max Nimg Nρ)) 1, ?_⟩
  intro j hj hΔ_small
  let k := φ j
  let Δ := method.trustRegionRadius k
  have hjLeft :
      max (max Nη Nhalf) (max Nimg Nρ) ≤ j :=
    le_trans (le_max_left _ _) hj
  have hjηHalf : max Nη Nhalf ≤ j := le_trans (le_max_left _ _) hjLeft
  have hjImgRho : max Nimg Nρ ≤ j := le_trans (le_max_right _ _) hjLeft
  have hjη : Nη ≤ j := le_trans (le_max_left _ _) hjηHalf
  have hjhalf : Nhalf ≤ j := le_trans (le_max_right _ _) hjηHalf
  have hjimg : Nimg ≤ j := le_trans (le_max_left _ _) hjImgRho
  have hjρ : Nρ ≤ j := le_trans (le_max_right _ _) hjImgRho
  have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
  have hk : 1 ≤ k := one_le_subseqIndex hφmono hj1
  have hη_here :
      η ≤
        compositeNonsmoothPsi
          method.problem.outerFunction
          method.problem.smoothMap
          1
          (method.iterate k) := by
    simpa [k] using hNη j hjη
  have hx_half : method.iterate k ∈ Metric.closedBall xStar (1 / 2 : ℝ) := by
    simpa [k] using hNhalf j hjhalf
  have hx_rho : method.iterate k ∈ Metric.closedBall xStar (ρ / 2) := by
    simpa [k] using hNρ j hjρ
  have hImageNear :
      method.problem.smoothMap (method.iterate k) ∈ Metric.ball yStar (εOuter / 2) := by
    simpa [k] using hNimg j hjimg
  have hBk_le : ‖method.hessianApproximation k‖ ≤ M :=
    hHessianBound hk
  have hdir_le_Δ : ‖method.direction k‖ ≤ Δ :=
    direction_norm_le_trustRegionRadius method hk
  have hΔ_nonneg : 0 ≤ Δ := by
    exact le_trans (norm_nonneg (method.direction k)) hdir_le_Δ
  have hδ_le_rho : δ ≤ ρ / 2 := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_scale : δ ≤ scaleBudget := by
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_le_curvature : δ ≤ curvatureBudget := by
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hΔ_le_rho : Δ ≤ ρ / 2 := le_trans hΔ_small hδ_le_rho
  have hΔ_le_one : Δ ≤ 1 := le_trans hΔ_small hδ_le_one
  have hΔ_le_scale : Δ ≤ scaleBudget := le_trans hΔ_small hδ_le_scale
  have hΔ_le_curvature : Δ ≤ curvatureBudget := le_trans hΔ_small hδ_le_curvature
  have hdir_le_rho : ‖method.direction k‖ ≤ ρ / 2 :=
    le_trans hdir_le_Δ hΔ_le_rho
  have hRemainder :
      ‖method.problem.smoothMap (method.trialPointAt k) -
            method.problem.smoothMap (method.iterate k) -
            fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ ≤
        εlin * ‖method.direction k‖ := by
    simpa [k, GeneralizedCompositeNonsmoothTrustRegionMethod.trialPointAt,
      CompositeNonsmoothTrustRegion.trialPoint, sub_eq_add_neg, add_assoc, add_left_comm,
      add_comm]
      using hRemainderBall (method.iterate k) hx_rho (method.direction k) hdir_le_rho
  have hx_one : method.iterate k ∈ Metric.closedBall xStar (1 : ℝ) :=
    Metric.closedBall_subset_closedBall (show (1 / 2 : ℝ) ≤ 1 by norm_num) hx_half
  have hDerivNorm : ‖fderiv ℝ method.problem.smoothMap (method.iterate k)‖ ≤ A :=
    hA (method.iterate k) hx_one
  have hDerivApply :
      ‖fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ ≤
        A * ‖method.direction k‖ := by
    exact
      (le_trans
        ((fderiv ℝ method.problem.smoothMap (method.iterate k)).le_opNorm _)
        (mul_le_mul_of_nonneg_right hDerivNorm (norm_nonneg _))).trans_eq (by ring)
  let S : ℝ := εlin + A + 1
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    linarith
  have hSΔ_quarter : S * Δ ≤ εOuter / 4 := by
    have hmul :
        S * Δ ≤ S * scaleBudget := mul_le_mul_of_nonneg_left hΔ_le_scale hS_nonneg
    have hS_ne : S ≠ 0 := by
      dsimp [S]
      linarith
    calc
      S * Δ ≤ S * scaleBudget := hmul
      _ = εOuter / 4 := by
            dsimp [scaleBudget, S]
            field_simp [hS_ne]
  have hRemQuarter :
      ‖method.problem.smoothMap (method.trialPointAt k) -
            method.problem.smoothMap (method.iterate k) -
            fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ ≤
        εOuter / 4 := by
    have hεlin_le_S : εlin ≤ S := by
      dsimp [S]
      linarith
    have h1 :
        εlin * ‖method.direction k‖ ≤ εlin * Δ :=
      mul_le_mul_of_nonneg_left hdir_le_Δ hεlin_nonneg
    have h2 :
        εlin * Δ ≤ S * Δ :=
      mul_le_mul_of_nonneg_right hεlin_le_S hΔ_nonneg
    exact le_trans hRemainder (le_trans h1 (le_trans h2 hSΔ_quarter))
  have hDerivQuarter :
      ‖fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ ≤
        εOuter / 4 := by
    have hA_le_S : A ≤ S := by
      dsimp [S]
      linarith
    have h1 :
        A * ‖method.direction k‖ ≤ A * Δ :=
      mul_le_mul_of_nonneg_left hdir_le_Δ hA_nonneg
    have h2 :
        A * Δ ≤ S * Δ :=
      mul_le_mul_of_nonneg_right hA_le_S hΔ_nonneg
    exact le_trans hDerivApply (le_trans h1 (le_trans h2 hSΔ_quarter))
  have hActualShift :
      ‖method.problem.smoothMap (method.trialPointAt k) -
          method.problem.smoothMap (method.iterate k)‖ ≤
        εOuter / 2 := by
    have hsplit :
        method.problem.smoothMap (method.trialPointAt k) -
            method.problem.smoothMap (method.iterate k) =
          (method.problem.smoothMap (method.trialPointAt k) -
              method.problem.smoothMap (method.iterate k) -
              fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)) +
            fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k) := by
      abel_nf
    calc
      ‖method.problem.smoothMap (method.trialPointAt k) -
            method.problem.smoothMap (method.iterate k)‖
          = ‖(method.problem.smoothMap (method.trialPointAt k) -
                method.problem.smoothMap (method.iterate k) -
                fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)) +
              fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ := by
              exact congrArg norm hsplit
      _ ≤ ‖method.problem.smoothMap (method.trialPointAt k) -
              method.problem.smoothMap (method.iterate k) -
              fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ +
            ‖fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ := by
            exact norm_add_le _ _
      _ ≤ εOuter / 4 + εOuter / 4 := by
            gcongr
      _ = εOuter / 2 := by ring
  have hActualInBall :
      method.problem.smoothMap (method.trialPointAt k) ∈
        Metric.closedBall yStar εOuter := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hImageNear
    have hsplit :
        method.problem.smoothMap (method.trialPointAt k) - yStar =
          (method.problem.smoothMap (method.trialPointAt k) -
              method.problem.smoothMap (method.iterate k)) +
            (method.problem.smoothMap (method.iterate k) - yStar) := by
      abel_nf
    calc
      ‖method.problem.smoothMap (method.trialPointAt k) - yStar‖
          = ‖(method.problem.smoothMap (method.trialPointAt k) -
                method.problem.smoothMap (method.iterate k)) +
              (method.problem.smoothMap (method.iterate k) - yStar)‖ := by
              rw [hsplit]
      _ ≤ ‖method.problem.smoothMap (method.trialPointAt k) -
              method.problem.smoothMap (method.iterate k)‖ +
            ‖method.problem.smoothMap (method.iterate k) - yStar‖ := by
            exact norm_add_le _ _
      _ ≤ εOuter / 2 + ‖method.problem.smoothMap (method.iterate k) - yStar‖ := by
            gcongr
      _ ≤ εOuter := by
            linarith
  have hLinearInBall :
      method.problem.smoothMap (method.iterate k) +
          fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k) ∈
        Metric.closedBall yStar εOuter := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hImageNear
    have hsplit :
        (method.problem.smoothMap (method.iterate k) +
              fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)) - yStar =
          fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k) +
            (method.problem.smoothMap (method.iterate k) - yStar) := by
      abel_nf
    calc
      ‖(method.problem.smoothMap (method.iterate k) +
            fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)) - yStar‖
          = ‖fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k) +
              (method.problem.smoothMap (method.iterate k) - yStar)‖ := by
              rw [hsplit]
      _ ≤ ‖fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ +
            ‖method.problem.smoothMap (method.iterate k) - yStar‖ := by
            exact norm_add_le _ _
      _ ≤ εOuter / 4 + ‖method.problem.smoothMap (method.iterate k) - yStar‖ := by
            gcongr
      _ ≤ εOuter := by
            linarith
  have hErrorBase :
      |method.actualReductionAt k - method.predictedReductionAt k| ≤
        (K : ℝ) *
            ‖method.problem.smoothMap (method.trialPointAt k) -
                method.problem.smoothMap (method.iterate k) -
                fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ +
          (1 / 2 : ℝ) * ‖method.hessianApproximation k‖ * ‖method.direction k‖ ^ (2 : ℕ) := by
    -- Keep the numerator estimate behind the existing generalized-owner bridge rather than
    -- reopening the reduction definitions inside the tail proof.
    exact
      actualPredictedError_le_outerLipLinearization_plusQuadratic
        method
        (k := k)
        (y := yStar)
        (r := εOuter)
        (K := K)
        hK
        hActualInBall
        hLinearInBall
  have hLinearTerm :
      (K : ℝ) *
          ‖method.problem.smoothMap (method.trialPointAt k) -
              method.problem.smoothMap (method.iterate k) -
              fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ ≤
        (η / 8) * Δ := by
    exact
      linearizationLipschitzTerm_le_etaEighth_mul_radius
        hK_nonneg
        hεlin_nonneg
        hRemainder
        hdir_le_Δ
        hΔ_nonneg
        hLinBudget
  have hCurvatureBudget :
      M * Δ ≤ η / 4 := by
    have hM_le : M ≤ M + 1 := by linarith
    have hmul :
        M * Δ ≤ M * curvatureBudget :=
      mul_le_mul_of_nonneg_left hΔ_le_curvature hM_nonneg
    have hmul' :
        M * curvatureBudget ≤ (M + 1) * curvatureBudget := by
      dsimp [curvatureBudget]
      gcongr
    have hM1_ne : M + 1 ≠ 0 := by linarith
    calc
      M * Δ ≤ M * curvatureBudget := hmul
      _ ≤ (M + 1) * curvatureBudget := hmul'
      _ = η / 4 := by
            dsimp [curvatureBudget]
            field_simp [hM1_ne]
  have hQuadraticTerm :
      (1 / 2 : ℝ) * ‖method.hessianApproximation k‖ * ‖method.direction k‖ ^ (2 : ℕ) ≤
        (η / 8) * Δ := by
    exact
      quadraticTailTerm_le_etaEighth_mul_radius
        (show 0 ≤ ‖method.hessianApproximation k‖ by positivity)
        hΔ_nonneg
        (norm_nonneg _)
        hdir_le_Δ
        (le_trans (mul_le_mul_of_nonneg_right hBk_le hΔ_nonneg) hCurvatureBudget)
  have hError :
      |method.actualReductionAt k - method.predictedReductionAt k| ≤
        (η / 4) * Δ := by
    calc
      |method.actualReductionAt k - method.predictedReductionAt k|
          ≤ (K : ℝ) *
                ‖method.problem.smoothMap (method.trialPointAt k) -
                    method.problem.smoothMap (method.iterate k) -
                    fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ +
              (1 / 2 : ℝ) * ‖method.hessianApproximation k‖ * ‖method.direction k‖ ^ (2 : ℕ) :=
            hErrorBase
      _ ≤ (η / 8) * Δ + (η / 8) * Δ := by
            gcongr
      _ = (η / 4) * Δ := by ring
  have hPredPos : 0 < method.predictedReductionAt k :=
    predictedReduction_pos_of_nostop method h_nostop hk
  have hPredLower :
      (η / 2) * Δ ≤ method.predictedReductionAt k := by
    -- The global curvature bound and the `ψ₁` lower bound provide the denominator lower bound on
    -- the same late small-radius stages.
    have hPredLowerBase :
        (η / 2) * Δ ≤
          trustRegionPredictedReduction
            (compositeNonsmoothTrustRegionModel
              method.problem
              (method.iterate k)
              (method.hessianApproximation k))
            (method.direction k) :=
      predictedReduction_halfEta_mul_radius_of_smallCurvature
        method.problem
        (method.iterate k)
        (method.direction k)
        (method.hessianApproximation k)
        (Δk := Δ)
        (η := η)
        (M := M)
        (method.direction_subproblem_solution k hk)
        hΔ_nonneg
        hΔ_le_one
        hη_here
        hBk_le
        (by linarith [hCurvatureBudget])
    rw [method.predictedReductionAt_eq, method.modelFunction_eq_stageModel]
    simpa [trustRegionPredictedReduction] using hPredLowerBase
  -- Finish with the scalar ratio criterion without reopening `actualReductionAt` or
  -- `predictedReductionAt`.
  simpa [k, Δ] using
    reductionRatio_gt_quarter_of_predictedLower_and_errorBound
      method
      (k := k)
      (η := η)
      hPredPos
      hPredLower
      hError

/-- Helper for Chapter14 Theorem 14.7.5: a subsequence with one fixed positive drop at every tail
step cannot stay bounded below. -/
private lemma false_of_subseqFixedDrop_against_bddBelow
    {u : ℕ → ℝ} {φ : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c)
    (hLower : BddBelow (u '' Set.range φ))
    {N : ℕ}
    (hDrop : ∀ j ≥ N, c ≤ u (φ j) - u (φ (j + 1))) :
    False := by
  rcases hLower with ⟨L, hL⟩
  have hTelescoping :
      ∀ t : ℕ, (t : ℝ) * c ≤ u (φ N) - u (φ (N + t)) := by
    intro t
    induction t with
    | zero =>
        simp
    | succ t iht =>
        have hStep : c ≤ u (φ (N + t)) - u (φ (N + t + 1)) :=
          hDrop (N + t) (Nat.le_add_right N t)
        have hStep' : c ≤ u (φ (N + t)) - u (φ (N + (t + 1))) := by
          simpa [Nat.add_assoc] using hStep
        have hGoal :
            ((t : ℝ) * c + c) ≤ u (φ N) - u (φ (N + (t + 1))) := by
          nlinarith
        simpa [Nat.cast_add, add_mul, one_mul, Nat.add_assoc, add_comm, add_left_comm]
          using hGoal
  rcases exists_nat_gt ((u (φ N) - L) / c) with ⟨t, ht⟩
  have ht' : u (φ N) - L < (t : ℝ) * c := by
    exact (div_lt_iff₀ hc).1 ht
  have hLowerTail : L ≤ u (φ (N + t)) := by
    exact hL ⟨φ (N + t), ⟨N + t, rfl⟩, rfl⟩
  have hTel := hTelescoping t
  nlinarith

/-- Helper for Chapter14 Theorem 14.7.5: cofinally many fixed interval drops can be resequenced
into a strict subsequence with one fixed drop at each step, contradicting boundedness below of
the objective trace. -/
private lemma cofinallyIntervalDrop_contradiction
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {c : ℝ}
    (hc : 0 < c)
    (hObjectiveBddBelow : BddBelow (method.problem '' Set.range method.iterate))
    (hCofinalDrop :
      ∀ N : ℕ,
        ∃ k l : ℕ,
          N ≤ k ∧
            k < l ∧
              c ≤
                method.problem (method.iterate k) -
                  method.problem (method.iterate l)) :
    False := by
  let u : ℕ → ℝ := fun k ↦ method.problem (method.iterate k)
  have hPairAfter :
      ∀ N : ℕ,
        ∃ p : ℕ × ℕ,
          N < p.1 ∧ p.1 < p.2 ∧ c ≤ u p.1 - u p.2 := by
    intro N
    rcases hCofinalDrop (N + 1) with ⟨k, l, hkN, hkl, hDrop⟩
    refine ⟨(k, l), lt_of_lt_of_le (Nat.lt_succ_self N) hkN, hkl, ?_⟩
    simpa [u] using hDrop
  let pair : ℕ → ℕ × ℕ :=
    Nat.rec
      (Classical.choose (hPairAfter 0))
      (fun _ prev ↦ Classical.choose (hPairAfter prev.2))
  let φ : ℕ → ℕ := fun j ↦ (pair j).1
  have hPairProp :
      ∀ j : ℕ,
        0 < (pair j).1 ∧
          (pair j).1 < (pair j).2 ∧
            c ≤ u (pair j).1 - u (pair j).2 := by
    intro j
    induction j with
    | zero =>
        -- The first chosen interval already starts after index `0`.
        simpa [pair] using (Classical.choose_spec (hPairAfter 0))
    | succ j ih =>
        have hNext :
            (pair j).2 < (pair (j + 1)).1 ∧
              (pair (j + 1)).1 < (pair (j + 1)).2 ∧
                c ≤ u (pair (j + 1)).1 - u (pair (j + 1)).2 := by
          simpa [pair] using (Classical.choose_spec (hPairAfter (pair j).2))
        refine ⟨lt_trans ih.1 (lt_trans ih.2.1 hNext.1), hNext.2.1, hNext.2.2⟩
  have hStepGap :
      ∀ j : ℕ, (pair j).2 < (pair (j + 1)).1 := by
    intro j
    simpa [pair] using (Classical.choose_spec (hPairAfter (pair j).2)).1
  have hφmono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ ?_
    intro j
    have hPairj := hPairProp j
    exact lt_trans hPairj.2.1 (hStepGap j)
  have hLowerSubseq : BddBelow (u '' Set.range φ) := by
    -- Restrict the lower bound from the whole objective trace to the chosen interval-start
    -- subsequence.
    refine hObjectiveBddBelow.mono ?_
    intro y hy
    rcases hy with ⟨k, hk, rfl⟩
    rcases hk with ⟨j, rfl⟩
    exact ⟨method.iterate (φ j), ⟨φ j, rfl⟩, rfl⟩
  have hSubseqDrop :
      ∀ j ≥ 0, c ≤ u (φ j) - u (φ (j + 1)) := by
    intro j _hj
    have hPairj := hPairProp j
    have hStageDrop :
        c ≤ u (φ j) - u ((pair j).2) := by
      simpa [φ] using hPairj.2.2
    have hEndPos : 1 ≤ (pair j).2 := Nat.succ_le_of_lt (lt_trans hPairj.1 hPairj.2.1)
    have hTailMono :
        u (φ (j + 1)) ≤ u ((pair j).2) := by
      -- The next interval start lies strictly after the current interval end, so objective
      -- monotonicity transfers the current interval drop to the subsequence step.
      exact
        objectiveAtIterate_le_of_nostop
          method
          h_nostop
          hEndPos
          (Nat.le_of_lt (hStepGap j))
    nlinarith
  -- Route correction: resequence the cofinal interval witnesses by their interval starts,
  -- then let monotonicity absorb the gap from one interval end to the next start.
  exact
    false_of_subseqFixedDrop_against_bddBelow
      hc
      hLowerSubseq
      (N := 0)
      hSubseqDrop

/-- Helper for Chapter14 Theorem 14.7.5: a convergent subsequence enters every positive-radius
closed ball around its limit infinitely often. -/
private lemma exists_subseqIndex_ge_mem_closedBall
    (method : Method n m l2Norm)
    {xStar : Point n} {φ : ℕ → ℕ}
    (hφTendsto : Tendsto (method.iterate ∘ φ) atTop (nhds xStar))
    {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∃ j ≥ N, method.iterate (φ j) ∈ Metric.closedBall xStar r := by
  rcases
      Filter.eventually_atTop.1
        (hφTendsto (Metric.closedBall_mem_nhds xStar hr)) with
    ⟨N0, hN0⟩
  refine ⟨max N N0, le_max_left _ _, ?_⟩
  -- Once the subsequence is eventually inside the closed ball, choose any later index.
  exact hN0 _ (le_max_right _ _)

/-- Helper for Chapter14 Theorem 14.7.5: the endpoint distance of an iterate interval is bounded
by the sum of its consecutive step lengths. -/
private lemma iterateEndpointDist_le_stepNormSum
    (method : Method n m l2Norm)
    {k l : ℕ}
    (hkl : k < l) :
    ‖method.iterate l - method.iterate k‖ ≤
      Finset.sum (Finset.Icc k (l - 1)) (fun i ↦ ‖method.iterate (i + 1) - method.iterate i‖) := by
  have hIccEq : Finset.Ico k l = Finset.Icc k (l - 1) := by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_Ico.mp hi with ⟨hki, hil⟩
      exact Finset.mem_Icc.mpr (by omega)
    · intro hi
      rcases Finset.mem_Icc.mp hi with ⟨hki, hil⟩
      exact Finset.mem_Ico.mpr (by omega)
  have hDist :
      dist (method.iterate k) (method.iterate l) ≤
        Finset.sum (Finset.Ico k l)
          (fun i ↦ dist (method.iterate i) (method.iterate (i + 1))) :=
    dist_le_Ico_sum_dist method.iterate (Nat.le_of_lt hkl)
  -- Rewrite the polygon inequality onto the `Icc k (l - 1)` interval used later in the
  -- episode telescope.
  rw [hIccEq] at hDist
  simpa [dist_eq_norm, dist_comm, norm_sub_rev] using hDist

/-- Helper for Chapter14 Theorem 14.7.5: exiting the outer closed ball after starting in the
inner ball forces at least `rOut / 2` of cumulative path length before the exit. -/
private lemma halfOuterRadius_le_pathLength_of_firstExit
    (method : Method n m l2Norm)
    {xStar : Point n} {rOut : ℝ} {k e : ℕ}
    (hkIn : method.iterate k ∈ Metric.closedBall xStar (rOut / 2))
    (heOut : method.iterate e ∉ Metric.closedBall xStar rOut)
    (hke : k < e) :
    rOut / 2 ≤
      Finset.sum (Finset.Icc k (e - 1)) (fun i ↦ ‖method.iterate (i + 1) - method.iterate i‖) := by
  have hkDist : dist (method.iterate k) xStar ≤ rOut / 2 := by
    simpa [Metric.mem_closedBall] using hkIn
  have heDist : rOut < dist (method.iterate e) xStar := by
    have hnot : ¬ dist (method.iterate e) xStar ≤ rOut := by
      simpa [Metric.mem_closedBall] using heOut
    exact lt_of_not_ge hnot
  have hEndpointDist : rOut / 2 ≤ dist (method.iterate e) (method.iterate k) := by
    have hTriangle :
        dist (method.iterate e) xStar ≤
          dist (method.iterate e) (method.iterate k) + dist (method.iterate k) xStar :=
      dist_triangle _ _ _
    nlinarith
  have hEndpointNorm : rOut / 2 ≤ ‖method.iterate e - method.iterate k‖ := by
    simpa [dist_eq_norm, dist_comm] using hEndpointDist
  -- The exit distance must be paid for by the interval path length.
  exact le_trans hEndpointNorm (iterateEndpointDist_le_stepNormSum method hke)

/-- Helper for Chapter14 Theorem 14.7.5: on any tail interval, the cumulative iterate
displacement is bounded by the corresponding cumulative trust-region radii. -/
private lemma stepNormSum_le_radiusSum
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {s k : ℕ}
    (hs : 1 ≤ s) :
    Finset.sum (Finset.Icc s (k - 1)) (fun i ↦ ‖method.iterate (i + 1) - method.iterate i‖) ≤
      Finset.sum (Finset.Icc s (k - 1)) method.trustRegionRadius := by
  -- Compare the path-length integrand to the radius term pointwise on the interval.
  refine Finset.sum_le_sum ?_
  intro i hi
  exact
    iterateStepNorm_le_trustRegionRadius
      method
      h_nostop
      (le_trans hs (Finset.mem_Icc.mp hi).1)

/-- Helper for Chapter14 Theorem 14.7.5: a tail radius budget below `rOut / 4` rules out any
later exit from `Metric.closedBall xStar rOut` after an inner-ball seed at stage `s`. -/
private lemma tailStaysInOuterBall_of_smallRadiusBudget
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {xStar : Point n} {rOut εTail : ℝ} {s : ℕ}
    (hs : 1 ≤ s)
    (hrOut_pos : 0 < rOut)
    (hsIn : method.iterate s ∈ Metric.closedBall xStar (rOut / 2))
    (hTailSum :
      ∀ {k : ℕ}, s ≤ k →
        Finset.sum (Finset.Icc s k) method.trustRegionRadius ≤ εTail)
    (hεTail : εTail ≤ rOut / 4) :
    ∀ {k : ℕ}, s ≤ k → method.iterate k ∈ Metric.closedBall xStar rOut := by
  intro k hk
  by_cases hks : k = s
  · subst hks
    -- The seed stage already lies in the smaller closed ball.
    exact Metric.closedBall_subset_closedBall (by nlinarith [hrOut_pos]) hsIn
  · have hsk : s < k := lt_of_le_of_ne hk (Ne.symm hks)
    by_contra hkOut
    have hPathLower :
        rOut / 2 ≤
          Finset.sum (Finset.Icc s (k - 1))
            (fun i ↦ ‖method.iterate (i + 1) - method.iterate i‖) :=
      halfOuterRadius_le_pathLength_of_firstExit method hsIn hkOut hsk
    have hPathUpper :
        Finset.sum (Finset.Icc s (k - 1))
            (fun i ↦ ‖method.iterate (i + 1) - method.iterate i‖) ≤
          Finset.sum (Finset.Icc s (k - 1)) method.trustRegionRadius :=
      stepNormSum_le_radiusSum method h_nostop hs
    have hTailUpper :
        Finset.sum (Finset.Icc s (k - 1)) method.trustRegionRadius ≤ εTail :=
      hTailSum (by omega)
    have : rOut / 2 ≤ εTail := le_trans hPathLower (le_trans hPathUpper hTailUpper)
    linarith [hrOut_pos]

/-- Helper for Chapter14 Theorem 14.7.5: once the ratio is strictly above `1 / 4`, the Step-3
radius update cannot shrink the next trust-region radius. -/
private lemma trustRegionRadius_le_succ_of_ratio_gt_quarter
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hRatio : (1 / 4 : ℝ) < method.reductionRatioAt k) :
    method.trustRegionRadius k ≤ method.trustRegionRadius (k + 1) := by
  have hContinue :
      method.epsilon < l2Norm (method.direction k).ofLp := by
    -- The stored radius recursion is available only on the continuing branch.
    simpa [l2Norm, lpNorm] using continueCondition_of_nostop method h_nostop hk
  have hRadius_nonneg : 0 ≤ method.trustRegionRadius k :=
    trustRegionRadius_nonneg method hk
  have hRatio' :
      ¬ GeneralizedCompositeNonsmoothTrustRegion.reductionRatioAt
            method.problem
            method.iterate
            method.hessianApproximation
            method.direction
            k <
          (1 / 4 : ℝ) := by
    simpa [GeneralizedCompositeNonsmoothTrustRegionMethod.reductionRatioAt] using
      not_lt.mpr hRatio.le
  rw [method.trustRegionRadius_succ k hk hContinue]
  rw [if_neg hRatio']
  split_ifs with hExpand
  · -- On the expanding branch the next radius is exactly `2 * Δ_k`.
    nlinarith
  · -- Otherwise the update keeps the current radius unchanged.
    exact le_rfl

/-- Helper for Chapter14 Theorem 14.7.5: a positive nondecreasing real tail cannot have all of
its interval sums uniformly bounded above. -/
private lemma false_of_smallTailBudget_and_monotonePositiveRadiusTail
    {u : ℕ → ℝ} {s : ℕ} {ε : ℝ}
    (hus : 0 < u s)
    (hmono : ∀ {k : ℕ}, s ≤ k → u k ≤ u (k + 1))
    (hBound : ∀ {k : ℕ}, s ≤ k → Finset.sum (Finset.Icc s k) u ≤ ε) :
    False := by
  have hTailLower : ∀ {k : ℕ}, s ≤ k → u s ≤ u k := by
    intro k hk
    rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
    clear hk
    induction t with
    | zero =>
        simp
    | succ t ih =>
        -- Stepwise monotonicity propagates the seed lower bound along the whole tail.
        have hstep : u (s + t) ≤ u (s + t + 1) := by
          exact hmono (by omega)
        simpa [Nat.add_assoc] using le_trans ih hstep
  obtain ⟨q, hq⟩ := exists_nat_gt (ε / u s)
  have hqmul : ε < (q : ℝ) * u s := by
    -- Use Archimedean growth to choose an interval long enough to outrun the budget `ε`.
    have hus_ne : u s ≠ 0 := ne_of_gt hus
    calc
      ε = (ε / u s) * u s := by field_simp [hus_ne]
      _ < (q : ℝ) * u s := by
            exact mul_lt_mul_of_pos_right hq hus
  have hqsucc :
      ε < ((q + 1 : ℕ) : ℝ) * u s := by
    have hstep :
        (q : ℝ) * u s < ((q + 1 : ℕ) : ℝ) * u s := by
      have hq_lt : (q : ℝ) < ((q + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_self q
      exact mul_lt_mul_of_pos_right hq_lt hus
    exact lt_trans hqmul hstep
  have hLower :
      ((q + 1 : ℕ) : ℝ) * u s ≤ Finset.sum (Finset.Icc s (s + q)) u := by
    -- Every term on the interval is at least the positive seed value `u s`.
    calc
      ((q + 1 : ℕ) : ℝ) * u s
          = Finset.sum (Finset.Icc s (s + q)) (fun _ ↦ u s) := by
              simp [Nat.card_Icc, Nat.add_assoc, mul_comm]
      _ ≤ Finset.sum (Finset.Icc s (s + q)) u := by
            refine Finset.sum_le_sum ?_
            intro i hi
            exact hTailLower (Finset.mem_Icc.mp hi).1
  have hUpper :
      Finset.sum (Finset.Icc s (s + q)) u ≤ ε :=
    hBound (Nat.le_add_right s q)
  linarith

/-- Helper for Chapter14 Theorem 14.7.5: inside one fixed local work ball, sufficiently small
trust-region radii and a bounded Hessian approximation force the reduction ratio to exceed
`1 / 4`. -/
private lemma reductionRatio_gt_quarter_of_smallRadiusInWorkBall
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {xStar : Point n} {yStar : Point m}
    {rOut η M εOuter εlin ρ A δw : ℝ} {K : NNReal}
    (hM_nonneg : 0 ≤ M)
    (hA_nonneg : 0 ≤ A)
    (hεlin_nonneg : 0 ≤ εlin)
    (hLinBudget : (K : ℝ) * εlin ≤ η / 8)
    (hPsiOuter :
      ∀ {k : ℕ},
        method.iterate k ∈ Metric.closedBall xStar rOut →
          η ≤
            compositeNonsmoothPsi
              method.problem.outerFunction
              method.problem.smoothMap
              1
              (method.iterate k))
    (hHessianOuter :
      ∀ {k : ℕ}, 1 ≤ k →
        method.iterate k ∈ Metric.closedBall xStar rOut →
          ‖method.hessianApproximation k‖ ≤ M)
    (hImageOuter :
      ∀ {k : ℕ},
        method.iterate k ∈ Metric.closedBall xStar rOut →
          method.problem.smoothMap (method.iterate k) ∈ Metric.ball yStar (εOuter / 2))
    (hRemainderOuter :
      ∀ {k : ℕ},
        method.iterate k ∈ Metric.closedBall xStar rOut →
          ‖method.direction k‖ ≤ ρ / 2 →
            ‖method.problem.smoothMap (method.trialPointAt k) -
                  method.problem.smoothMap (method.iterate k) -
                  fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ ≤
              εlin * ‖method.direction k‖)
    (hFDerivBound :
      ∀ {k : ℕ},
        method.iterate k ∈ Metric.closedBall xStar rOut →
          ‖fderiv ℝ method.problem.smoothMap (method.iterate k)‖ ≤ A)
    (hOuterLipschitz :
      LipschitzOnWith K method.problem.outerFunction (Metric.closedBall yStar εOuter))
    (hδw_le_rhoHalf : δw ≤ ρ / 2)
    (hδw_le_one : δw ≤ 1)
    (hScaleBudget : (εlin + A + 1) * δw ≤ εOuter / 4)
    (hδw_curvature_quarter : M * δw ≤ η / 4)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hx : method.iterate k ∈ Metric.closedBall xStar rOut)
    (hΔ_small : method.trustRegionRadius k ≤ δw) :
    (1 / 4 : ℝ) < method.reductionRatioAt k := by
  let Δ : ℝ := method.trustRegionRadius k
  have hηHere :
      η ≤
        compositeNonsmoothPsi
          method.problem.outerFunction
          method.problem.smoothMap
          1
          (method.iterate k) :=
    hPsiOuter hx
  have hBk_le : ‖method.hessianApproximation k‖ ≤ M :=
    hHessianOuter hk hx
  have hdir_le_Δ : ‖method.direction k‖ ≤ Δ := by
    simpa [Δ] using direction_norm_le_trustRegionRadius method hk
  have hΔ_nonneg : 0 ≤ Δ := by
    exact le_trans (norm_nonneg _) hdir_le_Δ
  have hImageNear :
      method.problem.smoothMap (method.iterate k) ∈ Metric.ball yStar (εOuter / 2) :=
    hImageOuter hx
  have hΔ_le_rho : Δ ≤ ρ / 2 := le_trans hΔ_small hδw_le_rhoHalf
  have hΔ_le_one : Δ ≤ 1 := le_trans hΔ_small hδw_le_one
  have hdir_le_rho : ‖method.direction k‖ ≤ ρ / 2 := le_trans hdir_le_Δ hΔ_le_rho
  have hRemainder :
      ‖method.problem.smoothMap (method.trialPointAt k) -
            method.problem.smoothMap (method.iterate k) -
            fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ ≤
        εlin * ‖method.direction k‖ :=
    hRemainderOuter hx hdir_le_rho
  have hDerivNorm : ‖fderiv ℝ method.problem.smoothMap (method.iterate k)‖ ≤ A :=
    hFDerivBound hx
  have hDerivApply :
      ‖fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ ≤
        A * ‖method.direction k‖ := by
    exact
      (le_trans
        ((fderiv ℝ method.problem.smoothMap (method.iterate k)).le_opNorm _)
        (mul_le_mul_of_nonneg_right hDerivNorm (norm_nonneg _))).trans_eq (by ring)
  have hS_nonneg : 0 ≤ εlin + A + 1 := by
    linarith
  have hSΔ_quarter : (εlin + A + 1) * Δ ≤ εOuter / 4 := by
    exact le_trans (mul_le_mul_of_nonneg_left hΔ_small hS_nonneg) hScaleBudget
  have hRemQuarter :
      ‖method.problem.smoothMap (method.trialPointAt k) -
            method.problem.smoothMap (method.iterate k) -
            fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ ≤
        εOuter / 4 := by
    have hεlin_le_S : εlin ≤ εlin + A + 1 := by
      linarith
    have h1 :
        εlin * ‖method.direction k‖ ≤ εlin * Δ :=
      mul_le_mul_of_nonneg_left hdir_le_Δ hεlin_nonneg
    have h2 :
        εlin * Δ ≤ (εlin + A + 1) * Δ :=
      mul_le_mul_of_nonneg_right hεlin_le_S hΔ_nonneg
    exact le_trans hRemainder (le_trans h1 (le_trans h2 hSΔ_quarter))
  have hDerivQuarter :
      ‖fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ ≤
        εOuter / 4 := by
    have hA_le_S : A ≤ εlin + A + 1 := by
      linarith
    have h1 :
        A * ‖method.direction k‖ ≤ A * Δ :=
      mul_le_mul_of_nonneg_left hdir_le_Δ hA_nonneg
    have h2 :
        A * Δ ≤ (εlin + A + 1) * Δ :=
      mul_le_mul_of_nonneg_right hA_le_S hΔ_nonneg
    exact le_trans hDerivApply (le_trans h1 (le_trans h2 hSΔ_quarter))
  have hActualShift :
      ‖method.problem.smoothMap (method.trialPointAt k) -
          method.problem.smoothMap (method.iterate k)‖ ≤
        εOuter / 2 := by
    have hsplit :
        method.problem.smoothMap (method.trialPointAt k) -
            method.problem.smoothMap (method.iterate k) =
          (method.problem.smoothMap (method.trialPointAt k) -
              method.problem.smoothMap (method.iterate k) -
              fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)) +
            fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k) := by
      abel_nf
    calc
      ‖method.problem.smoothMap (method.trialPointAt k) -
            method.problem.smoothMap (method.iterate k)‖
          = ‖(method.problem.smoothMap (method.trialPointAt k) -
                method.problem.smoothMap (method.iterate k) -
                fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)) +
              fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ := by
              exact congrArg norm hsplit
      _ ≤ ‖method.problem.smoothMap (method.trialPointAt k) -
              method.problem.smoothMap (method.iterate k) -
              fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ +
            ‖fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ := by
            exact norm_add_le _ _
      _ ≤ εOuter / 4 + εOuter / 4 := by
            gcongr
      _ = εOuter / 2 := by ring
  have hActualInBall :
      method.problem.smoothMap (method.trialPointAt k) ∈
        Metric.closedBall yStar εOuter := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hImageNear
    have hsplit :
        method.problem.smoothMap (method.trialPointAt k) - yStar =
          (method.problem.smoothMap (method.trialPointAt k) -
              method.problem.smoothMap (method.iterate k)) +
            (method.problem.smoothMap (method.iterate k) - yStar) := by
      abel_nf
    calc
      ‖method.problem.smoothMap (method.trialPointAt k) - yStar‖
          = ‖(method.problem.smoothMap (method.trialPointAt k) -
                method.problem.smoothMap (method.iterate k)) +
              (method.problem.smoothMap (method.iterate k) - yStar)‖ := by
              rw [hsplit]
      _ ≤ ‖method.problem.smoothMap (method.trialPointAt k) -
              method.problem.smoothMap (method.iterate k)‖ +
            ‖method.problem.smoothMap (method.iterate k) - yStar‖ := by
            exact norm_add_le _ _
      _ ≤ εOuter / 2 + ‖method.problem.smoothMap (method.iterate k) - yStar‖ := by
            gcongr
      _ ≤ εOuter := by linarith
  have hLinearInBall :
      method.problem.smoothMap (method.iterate k) +
          fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k) ∈
        Metric.closedBall yStar εOuter := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hImageNear
    have hsplit :
        (method.problem.smoothMap (method.iterate k) +
              fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)) -
            yStar =
          fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k) +
            (method.problem.smoothMap (method.iterate k) - yStar) := by
      abel_nf
    calc
      ‖(method.problem.smoothMap (method.iterate k) +
            fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)) -
          yStar‖
          = ‖fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k) +
              (method.problem.smoothMap (method.iterate k) - yStar)‖ := by
              rw [hsplit]
      _ ≤ ‖fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ +
            ‖method.problem.smoothMap (method.iterate k) - yStar‖ := by
            exact norm_add_le _ _
      _ ≤ εOuter / 4 + ‖method.problem.smoothMap (method.iterate k) - yStar‖ := by
            gcongr
      _ ≤ εOuter := by
            have hεOuter_pos : 0 < εOuter := by
              have hHalf_pos : 0 < εOuter / 2 := lt_of_le_of_lt (norm_nonneg _) hImageNear
              linarith
            have hImageNear_le :
                ‖method.problem.smoothMap (method.iterate k) - yStar‖ ≤ εOuter / 2 :=
              le_of_lt hImageNear
            calc
              εOuter / 4 + ‖method.problem.smoothMap (method.iterate k) - yStar‖
                  ≤ εOuter / 4 + εOuter / 2 := by
                    gcongr
              _ = 3 * εOuter / 4 := by ring
              _ ≤ εOuter := by nlinarith
  have hErrorBase :
      |method.actualReductionAt k - method.predictedReductionAt k| ≤
        (K : ℝ) *
            ‖method.problem.smoothMap (method.trialPointAt k) -
                method.problem.smoothMap (method.iterate k) -
                fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ +
          (1 / 2 : ℝ) * ‖method.hessianApproximation k‖ * ‖method.direction k‖ ^ (2 : ℕ) := by
    exact
      actualPredictedError_le_outerLipLinearization_plusQuadratic
        method
        (k := k)
        (y := yStar)
        (r := εOuter)
        (K := K)
        hOuterLipschitz
        hActualInBall
        hLinearInBall
  have hLinearTerm :
      (K : ℝ) *
          ‖method.problem.smoothMap (method.trialPointAt k) -
              method.problem.smoothMap (method.iterate k) -
              fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ ≤
        (η / 8) * Δ := by
    exact
      linearizationLipschitzTerm_le_etaEighth_mul_radius
        (show 0 ≤ (K : ℝ) by exact K.2)
        hεlin_nonneg
        hRemainder
        hdir_le_Δ
        hΔ_nonneg
        hLinBudget
  have hCurvatureBudget : M * Δ ≤ η / 4 := by
    exact le_trans (mul_le_mul_of_nonneg_left hΔ_small hM_nonneg) hδw_curvature_quarter
  have hBk_nonneg : 0 ≤ ‖method.hessianApproximation k‖ := norm_nonneg _
  have hQuadraticTerm :
      (1 / 2 : ℝ) * ‖method.hessianApproximation k‖ * ‖method.direction k‖ ^ (2 : ℕ) ≤
        (η / 8) * Δ := by
    exact
      quadraticTailTerm_le_etaEighth_mul_radius
        hBk_nonneg
        hΔ_nonneg
        (norm_nonneg _)
        hdir_le_Δ
        (le_trans (mul_le_mul_of_nonneg_right hBk_le hΔ_nonneg) hCurvatureBudget)
  have hError :
      |method.actualReductionAt k - method.predictedReductionAt k| ≤
        (η / 4) * Δ := by
    calc
      |method.actualReductionAt k - method.predictedReductionAt k|
          ≤ (K : ℝ) *
                ‖method.problem.smoothMap (method.trialPointAt k) -
                    method.problem.smoothMap (method.iterate k) -
                    fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ +
              (1 / 2 : ℝ) * ‖method.hessianApproximation k‖ *
                ‖method.direction k‖ ^ (2 : ℕ) := hErrorBase
      _ ≤ (η / 8) * Δ + (η / 8) * Δ := by
            exact add_le_add hLinearTerm hQuadraticTerm
      _ = (η / 4) * Δ := by ring
  have hPredPos : 0 < method.predictedReductionAt k :=
    predictedReduction_pos_of_nostop method h_nostop hk
  have hsmall : M * Δ ≤ η := by
    have hEta_nonneg : 0 ≤ η := by
      have hMul_nonneg : 0 ≤ M * Δ := mul_nonneg hM_nonneg hΔ_nonneg
      linarith
    nlinarith
  have hPredLower :
      (η / 2) * Δ ≤ method.predictedReductionAt k := by
    have hPredLowerBase :
        (η / 2) * Δ ≤
          trustRegionPredictedReduction
            (compositeNonsmoothTrustRegionModel
              method.problem
              (method.iterate k)
              (method.hessianApproximation k))
            (method.direction k) :=
      predictedReduction_halfEta_mul_radius_of_smallCurvature
        method.problem
        (method.iterate k)
        (method.direction k)
        (method.hessianApproximation k)
        (Δk := Δ)
        (η := η)
        (M := M)
        (method.direction_subproblem_solution k hk)
        hΔ_nonneg
        hΔ_le_one
        hηHere
        hBk_le
        hsmall
    rw [method.predictedReductionAt_eq, method.modelFunction_eq_stageModel]
    simpa [trustRegionPredictedReduction] using hPredLowerBase
  simpa [Δ] using
    reductionRatio_gt_quarter_of_predictedLower_and_errorBound
      method
      (k := k)
      (η := η)
      hPredPos
      hPredLower
      hError

/-- Helper for Chapter14 Theorem 14.7.5: if a tail repeatedly re-enters the inner work ball while
its radius budget is summable and every sufficiently small local stage has ratio above `1 / 4`,
then the radii become eventually monotone and contradict the tail budget. -/
private lemma false_of_smallTailBudget_and_workBallRatio
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {xStar : Point n} {φ : ℕ → ℕ} {rOut δw εTail : ℝ} {Ntail : ℕ}
    (hφmono : StrictMono φ)
    (hNtail : 1 ≤ Ntail)
    (hrOut_pos : 0 < rOut)
    (_hεTail_pos : 0 < εTail)
    (hεTail_le_small : εTail ≤ δw)
    (hεTail_le_outer : εTail ≤ rOut / 4)
    (hInnerEntries :
      ∀ N : ℕ, ∃ j ≥ N, method.iterate (φ j) ∈ Metric.closedBall xStar (rOut / 2))
    (hTailSum :
      ∀ {k : ℕ}, Ntail ≤ k →
        Finset.sum (Finset.Icc Ntail k) method.trustRegionRadius ≤ εTail)
    (hSmallRadiusRatio :
      ∀ {k : ℕ}, 1 ≤ k →
        method.iterate k ∈ Metric.closedBall xStar rOut →
        method.trustRegionRadius k ≤ δw →
        (1 / 4 : ℝ) < method.reductionRatioAt k) :
    False := by
  have hRadiusPos :
      ∀ {k : ℕ}, 1 ≤ k → 0 < method.trustRegionRadius k := by
    intro k hk
    exact
      lt_of_le_of_lt
        method.epsilon_nonneg
        (epsilon_lt_trustRegionRadius_of_nostop method h_nostop hk)
  have hSubseqIndex_ge_self : ∀ j : ℕ, j ≤ φ j := by
    intro j
    induction j with
    | zero =>
        exact Nat.zero_le _
    | succ j ih =>
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hφmono (Nat.lt_succ_self j)))
  let S : ℕ → ℝ := fun k ↦ Finset.sum (Finset.Icc 1 k) method.trustRegionRadius
  have hPrefixMono : Monotone S :=
    prefixSumIcc_mono_of_nonneg
      method.trustRegionRadius
      (fun hk ↦ trustRegionRadius_nonneg method hk)
  rcases hInnerEntries Ntail with ⟨j, hj_ge, hjIn⟩
  let s : ℕ := φ j
  have hsNtail : Ntail ≤ s := le_trans hj_ge (hSubseqIndex_ge_self j)
  have hs : 1 ≤ s := le_trans hNtail hsNtail
  have hsIn :
      method.iterate s ∈ Metric.closedBall xStar (rOut / 2) := by
    simpa [s] using hjIn
  have hTailRadiusSum :
      ∀ {k : ℕ}, s ≤ k →
        Finset.sum (Finset.Icc s k) method.trustRegionRadius ≤ εTail := by
    intro k hk
    have hNk : Ntail ≤ k := le_trans hsNtail hk
    have hBase : Finset.sum (Finset.Icc Ntail k) method.trustRegionRadius ≤ εTail := hTailSum hNk
    have hLaterEq :
        Finset.sum (Finset.Icc s k) method.trustRegionRadius = S k - S (s - 1) := by
      simpa [S, s] using
        sumIcc_eq_prefixSub
          method.trustRegionRadius
          (N := s)
          (k := k)
          hs
          hk
    have hBaseEq :
        Finset.sum (Finset.Icc Ntail k) method.trustRegionRadius = S k - S (Ntail - 1) := by
      simpa [S] using
        sumIcc_eq_prefixSub
          method.trustRegionRadius
          (N := Ntail)
          (k := k)
          hNtail
          hNk
    have hPrefixLe : S (Ntail - 1) ≤ S (s - 1) := by
      exact hPrefixMono (by omega)
    rw [hLaterEq]
    have hLaterLe : S k - S (s - 1) ≤ S k - S (Ntail - 1) := by
      linarith
    exact le_trans hLaterLe (by rwa [hBaseEq] at hBase)
  have hRadiusSmallTail :
      ∀ {k : ℕ}, s ≤ k → method.trustRegionRadius k ≤ εTail := by
    intro k hk
    have hk_mem : k ∈ Finset.Icc s k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
    have hterm :
        method.trustRegionRadius k ≤
          Finset.sum (Finset.Icc s k) method.trustRegionRadius := by
      exact
        Finset.single_le_sum
          (fun i hi ↦ trustRegionRadius_nonneg method (le_trans hs (Finset.mem_Icc.mp hi).1))
          hk_mem
    exact le_trans hterm (hTailRadiusSum hk)
  have hStayOuter :
      ∀ {k : ℕ}, s ≤ k → method.iterate k ∈ Metric.closedBall xStar rOut := by
    intro k hk
    exact
      tailStaysInOuterBall_of_smallRadiusBudget
        method
        h_nostop
        hs
        hrOut_pos
        hsIn
        (fun {k} hk' ↦ hTailRadiusSum hk')
        hεTail_le_outer
        hk
  have hRadiusMonoTail :
      ∀ {k : ℕ}, s ≤ k → method.trustRegionRadius k ≤ method.trustRegionRadius (k + 1) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans hs hk
    have hRadiusSmall :
        method.trustRegionRadius k ≤ δw := by
      exact le_trans (hRadiusSmallTail hk) hεTail_le_small
    have hRatio :
        (1 / 4 : ℝ) < method.reductionRatioAt k :=
      hSmallRadiusRatio hk1 (hStayOuter hk) hRadiusSmall
    exact trustRegionRadius_le_succ_of_ratio_gt_quarter method h_nostop hk1 hRatio
  have hRadiusSeedPos : 0 < method.trustRegionRadius s := hRadiusPos hs
  exact
    false_of_smallTailBudget_and_monotonePositiveRadiusTail
      (u := method.trustRegionRadius)
      (s := s)
      (ε := εTail)
      hRadiusSeedPos
      (fun {k} hk ↦ hRadiusMonoTail hk)
      (fun {k} hk ↦ hTailRadiusSum hk)

/-- Helper for Chapter14 Theorem 14.7.5: once the growth route has yielded a uniform bound on the
primitive Hessian sequence `B_k`, only the local bounded-Hessian contradiction remains. -/
private lemma false_of_noStationaryAccumulation_of_boundedHessian
    (method : Method n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate))
    (h_no_stationary :
      ∀ xStar : Point n,
        HasSubsequenceTendstoTo method.iterate xStar →
          ¬ IsClarkeStationaryPoint method.problem xStar)
    (hBoundedHessian :
      ∃ M : ℝ, ∀ ⦃k : ℕ⦄, 1 ≤ k → ‖method.hessianApproximation k‖ ≤ M) :
    False := by
  -- Route correction: the geometric support lemmas and the small-radius step-drop bridge are now
  -- available. The remaining blocker is only the discrete episode extractor that turns a first
  -- exit or trapped tail near `xStar` into one cofinal interval drop for
  -- `cofinallyIntervalDrop_contradiction`.
  rcases boundedIterate_hasConvergentSubsequence method h_bounded with
    ⟨xStar, φ, hφmono, hφTendsto⟩
  have hNoStationaryAt : ¬ IsClarkeStationaryPoint method.problem xStar := by
    -- Freeze one nonstationary cluster point coming from boundedness of the iterate sequence.
    exact h_no_stationary xStar ⟨φ, hφmono, hφTendsto⟩
  rcases
      nonstationaryTail_hasUniformPsiOneLowerBound
        method
        hφTendsto
        hNoStationaryAt with
    ⟨ηLocal, hηLocal_pos, hηLocal_tail⟩
  rcases hBoundedHessian with ⟨M0, hHessianBound0⟩
  let Mloc : ℝ := max M0 0
  have hMloc_nonneg : 0 ≤ Mloc := by
    dsimp [Mloc]
    exact le_max_right _ _
  have hHessianBound :
      ∀ {k : ℕ}, 1 ≤ k → ‖method.hessianApproximation k‖ ≤ Mloc := by
    intro k hk
    exact le_trans (hHessianBound0 hk) (le_max_left _ _)
  have hTailHalfBall :
      ∀ᶠ j in atTop, method.iterate (φ j) ∈ Metric.closedBall xStar (1 / 2 : ℝ) := by
    -- The convergent subsequence eventually stays in the fixed half-radius ball around `xStar`.
    exact hφTendsto (Metric.closedBall_mem_nhds xStar (by norm_num : (0 : ℝ) < 1 / 2))
  rcases
      exists_closedBall_psiOne_lowerBound_of_tail
        method
        (xStar := xStar)
        (φ := φ)
        (η := ηLocal)
        hφTendsto
        hηLocal_pos
        hηLocal_tail with
    ⟨rPsi, hrPsi_pos, hPsiLocal⟩
  have hObjectiveBddBelow :
      BddBelow (method.problem '' Set.range method.iterate) :=
    objectiveValues_bddBelow_of_boundedIterateRange method h_bounded
  rcases
      uniformPsiOneLowerBound_of_noStationaryAccumulation
        method
        h_bounded
        h_no_stationary with
    ⟨ηGlobal, hηGlobal_pos, NηGlobal, hηGlobal_tail⟩
  let yStar := method.problem.smoothMap xStar
  have hOuterLocal :
      LocallyLipschitzAt method.problem.outerFunction yStar :=
    convexOn_univ_locallyLipschitzAt
      method.problem.outerFunction
      yStar
      method.problem.outerFunction_convex
  rcases locallyLipschitzAt_iff.mp hOuterLocal with ⟨εOuter, hεOuter, K, hK⟩
  have hK_nonneg : 0 ≤ (K : ℝ) := K.2
  let ηWork : ℝ := ηLocal / 2
  have hηWork_pos : 0 < ηWork := by
    dsimp [ηWork]
    linarith
  have hηWork_nonneg : 0 ≤ ηWork := hηWork_pos.le
  let εlin : ℝ := ηWork / (8 * ((K : ℝ) + 1))
  have hεlin_pos : 0 < εlin := by
    have hden_pos : 0 < 8 * ((K : ℝ) + 1) := by positivity
    positivity
  have hεlin_nonneg : 0 ≤ εlin := hεlin_pos.le
  have hLinBudget : (K : ℝ) * εlin ≤ ηWork / 8 := by
    have hK_le : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
    have hKmul :
        (K : ℝ) * εlin ≤ ((K : ℝ) + 1) * εlin :=
      mul_le_mul_of_nonneg_right hK_le hεlin_nonneg
    have hK1_ne : (K : ℝ) + 1 ≠ 0 := by linarith
    calc
      (K : ℝ) * εlin ≤ ((K : ℝ) + 1) * εlin := hKmul
      _ = ηWork / 8 := by
            dsimp [εlin]
            field_simp [hK1_ne]
  rcases
      smoothMapLinearizationError_le_eps_mul_norm_nearCluster
        method
        (xStar := xStar)
        (εlin := εlin)
        hεlin_pos with
    ⟨ρ, hρ_pos, hRemainderBall⟩
  have hSmoothContAt : ContinuousAt method.problem.smoothMap xStar := by
    simpa using method.problem.smoothMap_contDiff.contDiffAt.continuousAt
  have hImageNear :
      method.problem.smoothMap ⁻¹' Metric.ball yStar (εOuter / 2) ∈ nhds xStar :=
    hSmoothContAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hεOuter))
  rcases Metric.mem_nhds_iff.mp hImageNear with ⟨rImg, hrImg_pos, hrImg_ball⟩
  let rOut : ℝ := min rPsi (min (ρ / 2) (rImg / 2))
  have hrOut_pos : 0 < rOut := by
    dsimp [rOut]
    exact lt_min hrPsi_pos (lt_min (half_pos hρ_pos) (half_pos hrImg_pos))
  have hrOut_le_rPsi : rOut ≤ rPsi := by
    dsimp [rOut]
    exact min_le_left _ _
  have hrOut_le_rhoHalf : rOut ≤ ρ / 2 := by
    dsimp [rOut]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hrOut_le_rImgHalf : rOut ≤ rImg / 2 := by
    dsimp [rOut]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hPsiOuter :
      ∀ x ∈ Metric.closedBall xStar rOut,
        ηWork ≤
          compositeNonsmoothPsi
            method.problem.outerFunction
            method.problem.smoothMap
            1
            x := by
    intro x hx
    exact hPsiLocal x (Metric.closedBall_subset_closedBall hrOut_le_rPsi hx)
  have hImageOuter :
      ∀ {k : ℕ},
        method.iterate k ∈ Metric.closedBall xStar rOut →
          method.problem.smoothMap (method.iterate k) ∈ Metric.ball yStar (εOuter / 2) := by
    intro k hx
    have hxBall : method.iterate k ∈ Metric.ball xStar rImg := by
      rw [Metric.mem_closedBall] at hx
      rw [Metric.mem_ball]
      have hrImgHalf_lt : rImg / 2 < rImg := by linarith
      have hrOut_lt_rImg : rOut < rImg := lt_of_le_of_lt hrOut_le_rImgHalf hrImgHalf_lt
      linarith
    exact hrImg_ball hxBall
  rcases
      smallRadiusRatio_gt_quarter_of_boundedHessianTail
        method
        (xStar := xStar)
        (φ := φ)
        (η := ηLocal)
        (M := Mloc)
        hφmono
        hφTendsto
        h_nostop
        hηLocal_pos
        hηLocal_tail
        hTailHalfBall
        hMloc_nonneg
        (by
          intro k hk
          exact hHessianBound hk) with
    ⟨δw0, hδw0_pos, Nδw, hδwRatio⟩
  let rIn : ℝ := rOut / 2
  have hrIn_pos : 0 < rIn := by
    dsimp [rIn]
    exact half_pos hrOut_pos
  have hrIn_le : rIn ≤ rOut := by
    dsimp [rIn]
    linarith
  have hInnerEntries :
      ∀ N : ℕ, ∃ j ≥ N, method.iterate (φ j) ∈ Metric.closedBall xStar rIn := by
    intro N
    -- The convergent subsequence returns to the smaller closed ball infinitely often.
    exact exists_subseqIndex_ge_mem_closedBall method hφTendsto hrIn_pos N
  have hHessianOuter :
      ∀ {k : ℕ}, 1 ≤ k →
        method.iterate k ∈ Metric.closedBall xStar rOut →
          ‖method.hessianApproximation k‖ ≤ Mloc := by
    intro k hk _hx
    exact hHessianBound hk
  rcases smoothMapFderiv_norm_bounded_onClosedBall method xStar rOut with
    ⟨A, hA_nonneg, hA⟩
  let scaleBudget : ℝ := εOuter / (4 * (εlin + A + 1))
  have hScaleBudget_pos : 0 < scaleBudget := by
    dsimp [scaleBudget]
    positivity
  rcases
      exists_workingRadiusThreshold
        (η := ηWork / 2)
        (M := Mloc)
        (δ := min (ρ / 2) scaleBudget)
        (by linarith)
        hMloc_nonneg
        (lt_min (half_pos hρ_pos) hScaleBudget_pos) with
    ⟨δw', hδw'_pos, hδw'_le_small, hδw'_le_one, hδw'_curvature⟩
  let δw : ℝ := min δw0 δw'
  have hδw_pos' : 0 < δw := by
    dsimp [δw]
    exact lt_min hδw0_pos hδw'_pos
  have hδw_le_old : δw ≤ δw0 := by
    exact min_le_left _ _
  have hδw_le_one : δw ≤ 1 := by
    exact le_trans (min_le_right _ _) hδw'_le_one
  have hδw_le_rhoHalf : δw ≤ ρ / 2 := by
    exact le_trans (min_le_right _ _) (le_trans hδw'_le_small (min_le_left _ _))
  have hδw_le_scale : δw ≤ scaleBudget := by
    exact le_trans (min_le_right _ _) (le_trans hδw'_le_small (min_le_right _ _))
  have hδw_curvature_quarter : Mloc * δw ≤ ηWork / 4 := by
    have hbase : Mloc * δw ≤ Mloc * δw' := by
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hMloc_nonneg
    have hquarter : Mloc * δw' ≤ ηWork / 4 := by
      dsimp [ηWork] at hδw'_curvature ⊢
      nlinarith
    exact le_trans hbase hquarter
  have hPsiOuterAt :
      ∀ {k : ℕ},
        method.iterate k ∈ Metric.closedBall xStar rOut →
          ηWork ≤
            compositeNonsmoothPsi
              method.problem.outerFunction
              method.problem.smoothMap
              1
              (method.iterate k) := by
    intro k hx
    exact hPsiOuter _ hx
  have hRemainderOuter :
      ∀ {k : ℕ},
        method.iterate k ∈ Metric.closedBall xStar rOut →
          ‖method.direction k‖ ≤ ρ / 2 →
            ‖method.problem.smoothMap (method.trialPointAt k) -
                  method.problem.smoothMap (method.iterate k) -
                  fderiv ℝ method.problem.smoothMap (method.iterate k) (method.direction k)‖ ≤
              εlin * ‖method.direction k‖ := by
    intro k hx hdir_le_rho
    simpa [method.trialPointAt_eq, CompositeNonsmoothTrustRegion.trialPoint, sub_eq_add_neg,
      add_assoc, add_left_comm, add_comm]
      using hRemainderBall (method.iterate k)
        (Metric.closedBall_subset_closedBall hrOut_le_rhoHalf hx)
        (method.direction k)
        hdir_le_rho
  have hFDerivBound :
      ∀ {k : ℕ},
        method.iterate k ∈ Metric.closedBall xStar rOut →
          ‖fderiv ℝ method.problem.smoothMap (method.iterate k)‖ ≤ A := by
    intro k hx
    exact hA (method.iterate k) hx
  have hScaleBudget :
      (εlin + A + 1) * δw ≤ εOuter / 4 := by
    have hS_nonneg : 0 ≤ εlin + A + 1 := by
      linarith
    have hmul :
        (εlin + A + 1) * δw ≤ (εlin + A + 1) * scaleBudget :=
      mul_le_mul_of_nonneg_left hδw_le_scale hS_nonneg
    have hS_ne : εlin + A + 1 ≠ 0 := by
      linarith
    calc
      (εlin + A + 1) * δw ≤ (εlin + A + 1) * scaleBudget := hmul
      _ = εOuter / 4 := by
            dsimp [scaleBudget]
            field_simp [hS_ne]
  have hSmallRadiusRatio :
      ∀ {k : ℕ}, 1 ≤ k →
        method.iterate k ∈ Metric.closedBall xStar rOut →
        method.trustRegionRadius k ≤ δw →
        (1 / 4 : ℝ) < method.reductionRatioAt k := by
    intro k hk hx hΔ_small
    exact
      reductionRatio_gt_quarter_of_smallRadiusInWorkBall
        method
        h_nostop
        hMloc_nonneg
        hA_nonneg
        hεlin_nonneg
        hLinBudget
        hPsiOuterAt
        hHessianOuter
        hImageOuter
        hRemainderOuter
        hFDerivBound
        hK
        hδw_le_rhoHalf
        hδw_le_one
        hScaleBudget
        hδw_curvature_quarter
        hk
        hx
        hΔ_small
  rcases hObjectiveBddBelow with ⟨L, hL⟩
  have hLowerValues : ∀ j : ℕ, L ≤ method.problem (method.iterate j) := by
    intro j
    exact hL ⟨method.iterate j, ⟨j, rfl⟩, rfl⟩
  obtain ⟨cψ, hcψ_pos, hPsiRadiusTail⟩ :=
    psiRadiusLowerBound_of_uniformPsiOneTail method hηGlobal_pos hηGlobal_tail
  let N0 : ℕ := max 1 NηGlobal
  have hN0 : 1 ≤ N0 := by
    dsimp [N0]
    exact Nat.le_max_left 1 NηGlobal
  have hPsiTail :
      ∀ {k : ℕ}, N0 ≤ k →
        cψ * method.trustRegionRadius k ≤
          compositeNonsmoothPsi
            method.problem.outerFunction
            method.problem.smoothMap
            (method.trustRegionRadius k)
            (method.iterate k) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans hN0 hk
    have hkη : NηGlobal ≤ k := by
      dsimp [N0] at hk
      exact le_trans (Nat.le_max_right 1 NηGlobal) hk
    exact hPsiRadiusTail hk1 hkη
  have hWeightedTail :
      ∀ {k : ℕ}, N0 ≤ k →
        Finset.sum (Finset.Icc N0 k) (fun i ↦
            largeRatioRadiusIncrement method i /
              (cψ + method.radiusUpperBound *
                (Mloc + 4 * 0 *
                  (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method i)))) ≤
          (method.problem (method.iterate N0) - L) / (cψ ^ 2 / 8) := by
    intro k hk
    exact
      largeRatioWeightedPrevPrefixSum_bounded
        method
        h_nostop
        (cψ := cψ)
        (c₅ := Mloc)
        (c₆ := 0)
        (L := L)
        hcψ_pos
        hMloc_nonneg
        (by norm_num)
        (by
          intro k hk
          simpa [zero_mul] using hHessianBound hk)
        hLowerValues
        hN0
        (by
          intro k hk
          exact hPsiTail hk)
        hk
  let a : ℝ := cψ + method.radiusUpperBound * Mloc
  let W : ℝ := (method.problem (method.iterate N0) - L) / (cψ ^ 2 / 8)
  have hRadiusUpper_pos : 0 < method.radiusUpperBound := by
    have hUpperAtOne :=
      method.trustRegionRadius_le_radiusUpperBound_at (k := 1) (by norm_num)
    rw [method.trustRegionRadius_one] at hUpperAtOne
    exact lt_of_lt_of_le method.initialRadius_pos hUpperAtOne
  have ha_pos : 0 < a := by
    -- The constant denominator keeps the positive `cψ` offset from the source proof.
    dsimp [a]
    have hprod_nonneg : 0 ≤ method.radiusUpperBound * Mloc := by
      positivity
    nlinarith
  have hWeightedConst :
      ∀ {k : ℕ}, N0 ≤ k →
        Finset.sum (Finset.Icc N0 k) (fun i ↦
            largeRatioRadiusIncrement method i / a) ≤
          W := by
    intro k hk
    -- Route correction: specialize the weighted source denominator to the bounded-Hessian
    -- zero-slope case `c₆ = 0`.
    simpa [a, W, mul_add, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]
      using hWeightedTail hk
  obtain ⟨Amax, hAmax⟩ :=
    largeRatioPrevPrefix_bounded_of_weightedSum
      method
      (a := a)
      (b := 0)
      (W := W)
      (N := N0)
      ha_pos
      (by norm_num)
      hN0
      (by
        intro k hk
        simpa [zero_mul] using hWeightedConst hk)
  have hAmax_nonneg : 0 ≤ Amax := by
    exact le_trans (largeRatioRadiusPrevPrefix_nonneg method 0) (hAmax 0)
  let Cprefix : ℝ := 4 * (method.trustRegionRadius 1 + Amax)
  have hCprefix_nonneg : 0 ≤ Cprefix := by
    dsimp [Cprefix]
    rw [method.trustRegionRadius_one]
    nlinarith [method.initialRadius_pos, hAmax_nonneg]
  have hPrefixBound :
      ∀ {k : ℕ}, 1 ≤ k →
        Finset.sum (Finset.Icc 1 k) method.trustRegionRadius ≤ Cprefix := by
    intro k hk
    have hPrefix :=
      partialRadiusPrefix_le_four_mul_initialPlusLargeRatioPrevPrefix method h_nostop hk
    dsimp [Cprefix]
    nlinarith [hPrefix, hAmax k, hAmax_nonneg, method.initialRadius_pos]
  let εTail : ℝ := min δw (rOut / 4)
  have hεTail_pos : 0 < εTail := by
    dsimp [εTail]
    refine lt_min hδw_pos' ?_
    nlinarith [hrOut_pos]
  obtain ⟨Ntail, hNtail, hTailSum⟩ :=
    tailSum_le_of_boundedPrefix
      method.trustRegionRadius
      hCprefix_nonneg
      hPrefixBound
      hεTail_pos
  have hεTail_le_small : εTail ≤ δw := by
    dsimp [εTail]
    exact min_le_left _ _
  have hεTail_le_outer : εTail ≤ rOut / 4 := by
    dsimp [εTail]
    exact min_le_right _ _
  have hInnerEntriesHalf :
      ∀ N : ℕ, ∃ j ≥ N, method.iterate (φ j) ∈ Metric.closedBall xStar (rOut / 2) := by
    intro N
    simpa [rIn] using hInnerEntries N
  exact
    false_of_smallTailBudget_and_workBallRatio
      method
      h_nostop
      hφmono
      hNtail
      hrOut_pos
      hεTail_pos
      hεTail_le_small
      hεTail_le_outer
      hInnerEntriesHalf
      (fun {k} hk ↦ hTailSum hk)
      (fun {k} hk hx hΔ_small ↦ hSmallRadiusRatio hk hx hΔ_small)

/-- Helper for Chapter14 Theorem 14.7.5: once the theorem-level contradiction has been reduced to
one global `ψ₁` tail lower bound, the remaining source work is exactly the discrete
`(14.7.21)`-`(14.7.26)` radius/Hessian argument. -/
private lemma false_of_noStationaryAccumulation_of_growth
    (method : Method n m l2Norm)
    (h_growth : SatisfiesHessianApproximationCondition14712 method)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate))
    (h_no_stationary :
      ∀ xStar : Point n,
        HasSubsequenceTendstoTo method.iterate xStar →
          ¬ IsClarkeStationaryPoint method.problem xStar) :
    False := by
  rcases
      uniformPsiOneLowerBound_of_noStationaryAccumulation
        method
        h_bounded
        h_no_stationary with
    ⟨η, hη_pos, Nη, hη_tail⟩
  have hObjectiveBddBelow :
      BddBelow (method.problem '' Set.range method.iterate) :=
    objectiveValues_bddBelow_of_boundedIterateRange method h_bounded
  rcases h_growth with ⟨c₅, c₆, hc₅_nonneg, hc₆_nonneg, hGrowth⟩
  rcases hObjectiveBddBelow with ⟨L, hL⟩
  obtain ⟨cψ, hcψ_pos, hPsiRadiusTail⟩ :=
    psiRadiusLowerBound_of_uniformPsiOneTail method hη_pos hη_tail
  let N0 : ℕ := max 1 Nη
  have hN0 : 1 ≤ N0 := by
    dsimp [N0]
    exact Nat.le_max_left 1 Nη
  have hLowerValues : ∀ j : ℕ, L ≤ method.problem (method.iterate j) := by
    intro j
    exact hL ⟨method.iterate j, ⟨j, rfl⟩, rfl⟩
  have hPsiTail :
      ∀ ⦃k : ℕ⦄, N0 ≤ k →
        cψ * method.trustRegionRadius k ≤
          compositeNonsmoothPsi
            method.problem.outerFunction
            method.problem.smoothMap
            (method.trustRegionRadius k)
            (method.iterate k) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans hN0 hk
    have hkη : Nη ≤ k := by
      dsimp [N0] at hk
      exact le_trans (Nat.le_max_right 1 Nη) hk
    exact hPsiRadiusTail hk1 hkη
  have hAcceptedDrop :
      ∀ {k : ℕ}, 1 ≤ k → (1 / 4 : ℝ) ≤ method.reductionRatioAt k →
        (1 / 4 : ℝ) *
            trustRegionPredictedReduction
              (method.modelFunction k)
              (method.direction k) ≤
          method.problem (method.iterate k) -
            method.problem (method.iterate (k + 1)) := by
    intro k hk hRatio
    exact
      objectiveDrop_ge_quarter_predictedReduction_of_ratio_ge_quarter
        method
        h_nostop
        hk
        hRatio
  have hRejectedQuarter :
      ∀ {k : ℕ}, 1 ≤ k → method.reductionRatioAt k < (1 / 4 : ℝ) →
        method.trustRegionRadius (k + 1) ≤ method.trustRegionRadius k / 4 := by
    intro k hk hRatio
    exact
      trustRegionRadius_succ_le_quarter_of_ratio_lt_quarter
        method
        h_nostop
        hk
        hRatio
  have hObjectiveMono :
      ∀ {k l : ℕ}, 1 ≤ k → k ≤ l →
        method.problem (method.iterate l) ≤ method.problem (method.iterate k) := by
    intro k l hk hkl
    exact objectiveAtIterate_le_of_nostop method h_nostop hk hkl
  have hLargeRatioExpand :
      ∀ {k : ℕ}, 1 ≤ k → (1 / 4 : ℝ) ≤ method.reductionRatioAt k →
        method.trustRegionRadius (k + 1) ≤ 2 * method.trustRegionRadius k := by
    intro k hk hRatio
    exact
      trustRegionRadius_succ_le_two_mul_of_ratio_ge_quarter
        method
        h_nostop
        hk
        hRatio
  have hWeightedTail :
      ∀ {k : ℕ}, N0 ≤ k →
        Finset.sum (Finset.Icc N0 k) (fun i ↦
            largeRatioRadiusIncrement method i /
              (cψ + method.radiusUpperBound *
                (c₅ + 4 * c₆ *
                  (method.trustRegionRadius 1 + largeRatioRadiusPrevPrefix method i)))) ≤
          (method.problem (method.iterate N0) - L) / (cψ ^ 2 / 8) := by
    intro k hk
    exact
      largeRatioWeightedPrevPrefixSum_bounded
        method
        h_nostop
        hcψ_pos
        hc₅_nonneg
        hc₆_nonneg
        hGrowth
        hLowerValues
        hN0
        hPsiTail
        hk
  let a : ℝ :=
    cψ + method.radiusUpperBound * (c₅ + 4 * c₆ * method.trustRegionRadius 1)
  let b : ℝ := 4 * method.radiusUpperBound * c₆
  let W : ℝ := (method.problem (method.iterate N0) - L) / (cψ ^ 2 / 8)
  have hRadiusUpper_pos : 0 < method.radiusUpperBound := by
    have hUpperAtOne :=
      method.trustRegionRadius_le_radiusUpperBound_at (k := 1) (by norm_num)
    rw [method.trustRegionRadius_one] at hUpperAtOne
    exact lt_of_lt_of_le method.initialRadius_pos hUpperAtOne
  have ha_pos : 0 < a := by
    -- The affine denominator keeps the positive `cψ` offset from the source proof.
    dsimp [a]
    have hRadiusOne_nonneg : 0 ≤ method.trustRegionRadius 1 := by
      simpa [method.trustRegionRadius_one] using method.initialRadius_pos.le
    have hprod_nonneg :
        0 ≤ method.radiusUpperBound * (c₅ + 4 * c₆ * method.trustRegionRadius 1) := by
      positivity
    nlinarith
  have hb_nonneg : 0 ≤ b := by
    -- The denominator slope is nonnegative because both the radius cap and `c₆` are.
    dsimp [b]
    positivity
  have hWeightedAffine :
      ∀ {k : ℕ}, N0 ≤ k →
        Finset.sum (Finset.Icc N0 k) (fun i ↦
            largeRatioRadiusIncrement method i /
              (a + b * largeRatioRadiusPrevPrefix method i)) ≤
          W := by
    intro k hk
    -- Freeze the source denominator once into the affine spelling `a + b * A_i`.
    simpa [a, b, W, mul_add, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm,
      mul_comm] using hWeightedTail hk
  obtain ⟨Amax, hAmax⟩ :=
    largeRatioPrevPrefix_bounded_of_weightedSum
      method
      ha_pos
      hb_nonneg
      hN0
      hWeightedAffine
  obtain ⟨M, hHessianBound⟩ :=
    hessianApproximationNorm_bounded_of_largeRatioPrevPrefix_bounded
      method
      h_nostop
      hc₆_nonneg
      hGrowth
      hAmax
  have hGlobalHessianBound :
      ∀ {k : ℕ}, 1 ≤ k → ‖method.hessianApproximation k‖ ≤ M := by
    intro k hk
    exact hHessianBound k hk
  -- Route correction: the source `(14.7.24)` to `(14.7.26)` bridge is now closed explicitly, so
  -- only the bounded-Hessian endgame remains.
  exact
    false_of_noStationaryAccumulation_of_boundedHessian
      method
      h_nostop
      h_bounded
      h_no_stationary
      ⟨M, by
        intro k hk
        exact hGlobalHessianBound hk⟩

/-- Chapter14 Theorem 14.7.5: let `method` be the
source-faithful modified Algorithm 14.7.1 run in which the primitive Hessian approximation
sequence `B_k` satisfies `(14.7.12)` instead of the special formula `(14.7.7)`. If the iterate
sequence `{x_k}` is bounded and the Step-2 stopping test never fires on positive stages, then
there exists an accumulation point `xStar` of `{x_k}`, formalized by a convergent subsequence
`φ`, and that limit is a stationary point of the composite nonsmooth optimization problem
`(14.6.1)`. The source-facing theorem remains specialized to the Chapter 14.7 `l2Norm`
trust-region surface, while the theorem-specific owner keeps `B_k` primitive and records the
textbook trust-region radius cap `Δ_k ≤ Δ̄`. -/
theorem exists_stationaryAccumulationPoint
    (method : Method n m l2Norm)
    (h_growth : SatisfiesHessianApproximationCondition14712 method)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate)) :
    ∃ xStar : Point n, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
        Tendsto (method.iterate ∘ φ) atTop (nhds xStar) ∧
        IsClarkeStationaryPoint method.problem xStar := by
  by_contra h_no_stationary_exist
  have h_no_stationary :
      ∀ xStar : Point n,
        HasSubsequenceTendstoTo method.iterate xStar →
          ¬ IsClarkeStationaryPoint method.problem xStar := by
    intro xStar hxSubseq hStationary
    rcases hxSubseq with ⟨φ, hφmono, hφTendsto⟩
    exact h_no_stationary_exist ⟨xStar, φ, hφmono, hφTendsto, hStationary⟩
  -- The theorem is now reduced to one global contradiction against the assumption that every
  -- accumulation point is nonstationary.
  exact
    false_of_noStationaryAccumulation_of_growth
      method
      h_growth
      h_nostop
      h_bounded
      h_no_stationary

/-- Theorem 14.7.5 rewritten through the Chapter 5 accumulation-point owner
`HasSubsequenceTendstoTo`, with the same explicit no-stop side condition on the source-facing
`l2Norm` trust-region run. -/
theorem exists_clarkeStationaryAccumulationPoint
    (method : Method n m l2Norm)
    (h_growth : SatisfiesHessianApproximationCondition14712 method)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate)) :
    ∃ xStar : Point n,
      HasSubsequenceTendstoTo method.iterate xStar ∧
        IsClarkeStationaryPoint method.problem xStar := by
  -- Repackage the subsequence witness from the source-facing theorem through
  -- `HasSubsequenceTendstoTo`.
  rcases
      exists_stationaryAccumulationPoint
        method
        h_growth
        h_nostop
        h_bounded with
    ⟨xStar, φ, hφmono, hφTendsto, hStationary⟩
  exact ⟨xStar, ⟨φ, hφmono, hφTendsto⟩, hStationary⟩

end GeneralizedCompositeNonsmoothTrustRegionMethod

end
