/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.CStarAlgebra.Matrix
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_2
import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_7_1
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_6_2

noncomputable section

open scoped Matrix.Norms.L2Operator

section

variable {n m : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ValuePoint" => EuclideanSpace ℝ (Fin m)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- Domain sampling:
-- * primary domain: Chapter 14's composite nonsmooth trust-region model and its predicted
--   reduction bound;
-- * core/canonical owners inspected upstream:
--   `compositeNonsmoothTrustRegionModel`,
--   `IsCompositeNonsmoothTrustRegionSolution` from `Algorithm_14_7_1`,
--   `compositeNonsmoothPsi` from `Lemma_14_6_2`,
--   and the Section 14.6 Jacobian owner `compositeNonsmoothJacobianTranspose` from
--   `Lemma_14_6_1`;
-- * layer triage for this file: the theorem remains source-facing, while its inputs now reuse the
--   existing chapter owners instead of redeclaring parallel local wrappers.

/-- Helper for Chapter14 Lemma 14.7.4: on Euclidean space over `ℝ`, the coordinate `dotProduct`
is the inner product. -/
private lemma dotProduct_eq_inner
    (u v : Point) :
    dotProduct u v = inner ℝ u v := by
  -- Convert the coordinate expression to the canonical inner-product surface once.
  calc
    dotProduct u v = dotProduct v u := by rw [dotProduct_comm]
    _ = inner ℝ v u := by
          simpa [dotProduct_comm] using (EuclideanSpace.inner_eq_star_dotProduct v u).symm
    _ = inner ℝ u v := by rw [real_inner_comm]

/-- Helper for Chapter14 Lemma 14.7.4: any feasible comparison step gives a lower predicted
reduction than the trust-region minimizer `dk`. -/
lemma trustRegionPredictedReduction_ge_of_norm_le
    (problem : CompositeNonsmoothOptimizationProblem n m)
    (xk dk d : Point) (Bk : MatrixN) (Δk : ℝ)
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

/-- Helper for Chapter14 Lemma 14.7.4: along a scaled ray, the predicted reduction is `χ`
minus the quadratic term evaluated at the unscaled direction. -/
lemma scaledTrustRegionPredictedReduction_eq_chi_sub_quadratic
    (problem : CompositeNonsmoothOptimizationProblem n m)
    (xk d : Point) (Bk : MatrixN) (α : ℝ) :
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
  -- Expand the trust-region model at `0` and `α • d`, then factor the quadratic ray term.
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

/-- Helper for Chapter14 Lemma 14.7.4: the quadratic term is controlled by the matrix operator
norm times `‖d‖²`. -/
lemma quadraticTerm_le_matrixOpNorm_mul_normSq
    (Bk : MatrixN) (d : Point) :
    dotProduct d (Bk.mulVec d) ≤ ‖Bk‖ * ‖d‖ ^ (2 : ℕ) := by
  have hinner :
      dotProduct d ((Matrix.toEuclideanLin Bk) d) = inner ℝ ((Matrix.toEuclideanLin Bk) d) d := by
    have hdot := EuclideanSpace.inner_eq_star_dotProduct ((Matrix.toEuclideanLin Bk) d) d
    rw [Matrix.ofLp_toEuclideanLin_apply] at hdot
    simpa [dotProduct_comm] using hdot.symm
  have hmulVec :
      ‖(Matrix.toEuclideanLin Bk) d‖ ≤ ‖Bk‖ * ‖d‖ := by
    simpa [Matrix.toEuclideanLin_apply] using Matrix.l2_opNorm_mulVec Bk d
  -- Bound the quadratic form by Cauchy-Schwarz and the matrix operator norm estimate.
  calc
    dotProduct d (Bk.mulVec d) = dotProduct d ((Matrix.toEuclideanLin Bk) d) := by
      change d.ofLp ⬝ᵥ Bk.mulVec d.ofLp = d.ofLp ⬝ᵥ ((Matrix.toEuclideanLin Bk) d).ofLp
      rw [Matrix.ofLp_toEuclideanLin_apply]
    _ = inner ℝ ((Matrix.toEuclideanLin Bk) d) d := hinner
    _ ≤ ‖(Matrix.toEuclideanLin Bk) d‖ * ‖d‖ := real_inner_le_norm _ _
    _ ≤ (‖Bk‖ * ‖d‖) * ‖d‖ := by
          exact mul_le_mul_of_nonneg_right hmulVec (norm_nonneg _)
    _ = ‖Bk‖ * ‖d‖ ^ (2 : ℕ) := by
          rw [pow_two]
          ring

/-- Helper for Chapter14 Lemma 14.7.4: if `α c ≤ ψ`, then the generic quadratic lower bound
already yields the Cauchy-type lower bound `(1 / 2) ψ α`. -/
lemma scaledQuadraticLowerBound_of_mul_le
    {ψ c α : ℝ}
    (hψ : 0 ≤ ψ) (hc : 0 ≤ c)
    (hα : 0 ≤ α) (hα_le : α ≤ 1)
    (hαc_le : α * c ≤ ψ) :
    α * ψ - (1 / 2 : ℝ) * α ^ (2 : ℕ) * c ≥ (1 / 2 : ℝ) * ψ * α := by
  -- This is a scalar inequality once the product constraint `α c ≤ ψ` is available.
  nlinarith

/-- Chapter14 Lemma 14.7.4: if `dk` solves the composite nonsmooth trust-region subproblem
`(14.7.1)`-`(14.7.2)` on the Euclidean trust-region ball `‖d‖ ≤ Δ_k`, built from the canonical
Jacobian transpose `A(x) = ∇ f(x)ᵀ`, then the canonical predicted reduction `φ_k(0) - φ_k(dk)` is
bounded below by the standard trust-region expression involving `ψ_(Δ_k)(x_k)`. To avoid Lean's
`/ 0 = 0` convention from silently weakening the source formula when `‖Bk‖ = 0`, the
zero-operator-norm case is stated explicitly. -/
theorem compositeNonsmoothTrustRegionPredictedReductionLowerBound
    (problem : CompositeNonsmoothOptimizationProblem n m)
    (xk dk : Point) (Bk : MatrixN) (Δk : ℝ)
    (hdk : IsCompositeNonsmoothTrustRegionSolution
      l2Norm
      problem
      xk
      Bk
      Δk
      dk) :
    (trustRegionPredictedReduction
        (compositeNonsmoothTrustRegionModel
          problem
          xk
          Bk)
        dk ≥
      if ‖Bk‖ = 0 then
        (1 / 2 : ℝ) *
          compositeNonsmoothPsi problem.outerFunction problem.smoothMap Δk xk
      else
        (1 / 2 : ℝ) *
          compositeNonsmoothPsi problem.outerFunction problem.smoothMap Δk xk *
            min (1 : ℝ)
              (compositeNonsmoothPsi problem.outerFunction problem.smoothMap Δk xk /
                (‖Bk‖ * Δk ^ 2))) := by
  -- Route correction: now that the upstream duplicate-owner collision is repaired, follow the
  -- source proof directly by comparing `dk` with scaled maximizers of `χ` on `‖d‖ ≤ Δk`.
  let φ : Point → ℝ := compositeNonsmoothTrustRegionModel problem xk Bk
  let ψ : ℝ := compositeNonsmoothPsi problem.outerFunction problem.smoothMap Δk xk
  let c : ℝ := ‖Bk‖ * Δk ^ (2 : ℕ)
  have hΔ_nonneg : 0 ≤ Δk := by
    -- Feasibility of the trust-region minimizer forces the radius to be nonnegative.
    rcases
        (isCompositeNonsmoothTrustRegionSolution_iff l2Norm problem xk Bk Δk dk).1 hdk with
      ⟨hfeas, _⟩
    have hnorm_nonneg : 0 ≤ l2Norm dk.ofLp := by
      simpa [l2Norm, lpNorm] using (norm_nonneg dk)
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
    -- The matrix norm and the squared radius are both nonnegative.
    positivity
  have hscaled_bound :
      ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 →
        trustRegionPredictedReduction φ dk ≥
          α * ψ - (1 / 2 : ℝ) * α ^ (2 : ℕ) * c := by
    intro α hα_nonneg hα_le
    have htrial_norm : ‖α • dBar‖ ≤ Δk := by
      -- Scaling a feasible maximizer by `α ∈ [0,1]` stays inside the trust-region ball.
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_nonneg]
      nlinarith
    have hcompare :
        trustRegionPredictedReduction φ dk ≥
          trustRegionPredictedReduction φ (α • dBar) :=
      trustRegionPredictedReduction_ge_of_norm_le problem xk dk (α • dBar) Bk Δk hdk htrial_norm
    have hchi_zero :
        compositeNonsmoothChi problem.outerFunction problem.smoothMap xk (0 : Point) = 0 := by
      -- The zero step leaves the outer function unchanged.
      simp [compositeNonsmoothChi_apply]
    have hchi_scaled :
        α * compositeNonsmoothChi problem.outerFunction problem.smoothMap xk dBar ≤
          compositeNonsmoothChi problem.outerFunction problem.smoothMap xk (α • dBar) := by
      -- Concavity of `χ(xk, ·)` upgrades the maximizer at `dBar` to every shorter ray point.
      have hconc :
          α * compositeNonsmoothChi problem.outerFunction problem.smoothMap xk dBar +
              (1 - α) *
                compositeNonsmoothChi problem.outerFunction problem.smoothMap xk (0 : Point) ≤
            compositeNonsmoothChi problem.outerFunction problem.smoothMap xk
              (α • dBar + (1 - α) • (0 : Point)) := by
        simpa [smul_eq_mul] using
          (compositeNonsmoothChi_concaveOn
            problem.outerFunction
            problem.smoothMap
            xk
            problem.outerFunction_convex).2
              (by simp : dBar ∈ Set.univ)
              (by simp : (0 : Point) ∈ Set.univ)
              hα_nonneg
              (sub_nonneg.mpr hα_le)
              (by linarith)
      simpa [hchi_zero, smul_eq_mul] using hconc
    have hquad :
        dotProduct dBar (Bk.mulVec dBar) ≤ ‖Bk‖ * ‖dBar‖ ^ (2 : ℕ) :=
      quadraticTerm_le_matrixOpNorm_mul_normSq Bk dBar
    have hnormsq :
        ‖dBar‖ ^ (2 : ℕ) ≤ Δk ^ (2 : ℕ) := by
      nlinarith [norm_nonneg dBar, hdBar_norm, hΔ_nonneg]
    have hquad_ball :
        ‖Bk‖ * ‖dBar‖ ^ (2 : ℕ) ≤ ‖Bk‖ * Δk ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonneg_left hnormsq (norm_nonneg Bk)
    have hquad_bound :
        (1 / 2 : ℝ) * α ^ (2 : ℕ) * dotProduct dBar (Bk.mulVec dBar) ≤
          (1 / 2 : ℝ) * α ^ (2 : ℕ) * c := by
      -- Replace the quadratic form by the matrix operator norm and then by `Δk²`.
      calc
        (1 / 2 : ℝ) * α ^ (2 : ℕ) * dotProduct dBar (Bk.mulVec dBar)
            ≤ (1 / 2 : ℝ) * α ^ (2 : ℕ) * (‖Bk‖ * ‖dBar‖ ^ (2 : ℕ)) := by
              gcongr
        _ ≤ (1 / 2 : ℝ) * α ^ (2 : ℕ) * (‖Bk‖ * Δk ^ (2 : ℕ)) := by
              exact mul_le_mul_of_nonneg_left hquad_ball (by positivity)
        _ = (1 / 2 : ℝ) * α ^ (2 : ℕ) * c := by
              simp [c]
    -- Assemble the minimizing-step comparison, the concavity lower bound on `χ`, and the
    -- operator-norm control of the quadratic term.
    calc
      trustRegionPredictedReduction φ dk
          ≥ trustRegionPredictedReduction φ (α • dBar) := hcompare
      _ = compositeNonsmoothChi problem.outerFunction problem.smoothMap xk (α • dBar) -
            (1 / 2 : ℝ) * α ^ (2 : ℕ) * dotProduct dBar (Bk.mulVec dBar) := by
            simpa [φ] using
              scaledTrustRegionPredictedReduction_eq_chi_sub_quadratic
                problem xk dBar Bk α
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
      have hmain := hscaled_bound (α := 1) (by norm_num) (by norm_num)
      have hscalar :
          (1 : ℝ) * ψ - (1 / 2 : ℝ) * (1 : ℝ) ^ (2 : ℕ) * c ≥
            (1 / 2 : ℝ) * ψ * (1 : ℝ) := by
        have hmul : (1 : ℝ) * c ≤ ψ := by
          simp [c, hBk, hψ_nonneg]
        exact
          scaledQuadraticLowerBound_of_mul_le
            hψ_nonneg hc_nonneg (by norm_num) (by norm_num) hmul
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
    have hmain := hscaled_bound (α := α) hα_nonneg hα_le
    have hscalar :
        α * ψ - (1 / 2 : ℝ) * α ^ (2 : ℕ) * c ≥ (1 / 2 : ℝ) * ψ * α := by
      exact
        scaledQuadraticLowerBound_of_mul_le
          hψ_nonneg hc_nonneg hα_nonneg hα_le hαc_le
    have hα_bound :
        trustRegionPredictedReduction φ dk ≥ (1 / 2 : ℝ) * ψ * α := by
      nlinarith
    simpa [φ, ψ, c, α, hBk] using hα_bound

end
