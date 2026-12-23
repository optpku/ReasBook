/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Unit
import ReasLib.Optimization.LineSearch.NegativeCurvature.ScaledDirection
import ReasLib.Analysis.Normed.EigenvalueLimit
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Common

noncomputable section

open Filter
open Module.End

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

/-- A unit least-eigenvector scaled by the square root of the clipped negative
part satisfies both direction comparisons with constants one. -/
lemma norm_sq_scaled_negativeCurvatureDirection (u : Point) (hu : ‖u‖ = 1) (μ : ℝ) :
    ‖Real.sqrt (min 1 (max (-μ) 0)) • u‖ ^ 2 = min 1 (max (-μ) 0) ∧
    ‖Real.sqrt (min 1 (max (-μ) 0)) • u‖ ^ 2 ≤ max (-μ) 0 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hu, mul_one,
    Real.sq_sqrt (le_min zero_le_one (le_max_right _ _))]
  exact ⟨rfl, min_le_right _ _⟩

/-- Second-order conclusions from vanishing displacements. -/
theorem secondOrderStepRule_scaled_of_steps
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α μ : ℕ → ℝ}
    {x₀ : Point} {ρ σ c C : ℝ}
    (hD : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D)
    (hK : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hS : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (hSeq : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLeast : ∀ k, IsLeast
      {v : ℝ | Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) v}
      (μ k))
    (hd : ∀ k, hessianAt f (x k) (d k) = μ k • d k)
    (hc : 0 < c)
    (hl : ∀ k, c * min 1 (max (-μ k) 0) ≤ ‖d k‖ ^ 2)
    (hstep : Tendsto (fun k => x (k+1) - x k) atTop (nhds 0))
    (hu : ∀ k, ‖d k‖ ^ 2 ≤ C * max (-μ k) 0) :
    ∃ y ∈ negativeCurvatureLevelSet D f x₀, Tendsto x atTop (nhds y) ∧
      IsStationaryPoint f y ∧ HasPositiveSemidefiniteHessianAt f y ∧
      (Set.Infinite {k : ℕ | ¬ HasPositiveSemidefiniteHessianAt f (x k)} →
        Module.End.HasEigenvalue (hessianAt f y).toLinearMap 0) := by
  have hcurve : Tendsto (fun k => μ k * ‖d k‖ ^ 2) atTop (nhds 0) := by
    refine Tendsto.congr' ?_
      (negativeCurvatureDirection_hessianQuadratic_tendsto_zero hD hC2 hK hSeq)
    exact Eventually.of_forall fun k =>
      hessianQuadraticAt_eq_mul_normSq_of_eigenvector (hd k)
  obtain ⟨-, hneg⟩ :=
    NegativeCurvature.tendsto_zero_of_scaled_curvature hc hl hu hcurve
  obtain ⟨y, hy, hxy⟩ := finiteCluster_tendsto_of_steps_tendsto_zero hK
    (secondOrderStepRule_iterates_memLevelSet hSeq) hS
    (fun hφ hφx => accumulationPoint_stationaryPointsInLevelSet_of_secondOrderStepRule
      hD hC2 hK hSeq hφ hφx) hstep
  have hLower (b : ℝ) (hb' : b < 0) : ∀ᶠ k in atTop, b < μ k := by
    filter_upwards [hneg.eventually (gt_mem_nhds (neg_pos.mpr hb'))] with k hk
    exact neg_lt_neg_iff.mp ((le_max_left _ _).trans_lt hk)
  refine ⟨y, hy.1, hxy, hy.2, ?_, ?_⟩
  · exact secondOrderStepRule_clusterPoint_hasPositiveSemidefiniteHessian_of_eventually_gt
      hD hC2 hK hSeq hLeast hLower strictMono_id hxy
  intro hinf
  have hf : ∃ᶠ k in atTop, ¬ HasPositiveSemidefiniteHessianAt f (x k) := by
    refine frequently_atTop.2 fun n => ?_
    obtain ⟨k,hk,hn⟩ := hinf.exists_gt n
    exact ⟨k,hn.le,hk⟩
  obtain ⟨φ,hφ,hbad⟩ := Filter.extraction_of_frequently_atTop hf
  have hm (j : ℕ) : μ (φ j) < 0 := by
    let k := φ j
    have hC : ContDiffAt ℝ 2 f (x k) := hC2.contDiffAt (hD.mem_nhds (hSeq.mem_domain k))
    apply lt_of_not_ge
    intro hk
    apply hbad j
    refine ⟨?_, fun z => ?_⟩
    · have hGrad : ContDiffAt ℝ 1 (gradient f) (x k) := by
        change ContDiffAt ℝ 1 (((InnerProductSpace.toDual ℝ Point).symm) ∘ fderiv ℝ f) (x k)
        exact (InnerProductSpace.toDual ℝ Point).symm.contDiff.contDiffAt.comp _
          hC.fderiv_right_succ
      exact hGrad.differentiableAt_one
    · by_cases hz : z = 0
      · simp [hz, hessianQuadraticAt]
      exact (mul_nonneg hk (sq_nonneg ‖z‖)).trans
        (leastEigenvalue_le_hessianQuadraticFixedDirection f hz hC
          (secondOrderStepRuleLeastEigenvalueIsLeastHessianAt hLeast k))
  have hμ : Tendsto (μ ∘ φ) atTop (nhds 0) := by
    have heq : (μ ∘ φ) = fun j => -max (-μ (φ j)) 0 := by
      funext j
      simp only [Function.comp_apply, max_eq_left (neg_pos.mpr (hm j)).le, neg_neg]
    rw [heq]
    simpa only [Function.comp_def, neg_zero] using (hneg.comp hφ.tendsto_atTop).neg
  have hH : ContinuousAt (hessianAt f) y :=
    continuousAt_gradientFDeriv_of_contDiffOn f hD hC2 hy.1.1
  exact Module.End.HasEigenvalue.of_tendsto_of_compact_sphere
    (isCompact_sphere _ _) (hH.tendsto.comp (hxy.comp hφ.tendsto_atTop)) hμ
    (fun j => (secondOrderStepRuleLeastEigenvalueIsLeastHessianAt hLeast (φ j)).1)

/-- Complete convergence criterion for scaled directions. -/
theorem secondOrderStepRule_scaled_iff_weight
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α μ : ℕ → ℝ}
    {x₀ : Point} {ρ σ c C : ℝ}
    (hD : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D)
    (hK : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hS : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (hSeq : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLeast : ∀ k, IsLeast
      {v : ℝ | Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) v}
      (μ k))
    (hd : ∀ k, hessianAt f (x k) (d k) = μ k • d k)
    (hc : 0 < c)
    (hl : ∀ k, c * min 1 (max (-μ k) 0) ≤ ‖d k‖ ^ 2)
    (hu : ∀ k, ‖d k‖ ^ 2 ≤ C * max (-μ k) 0) :
    (∃ y ∈ negativeCurvatureLevelSet D f x₀, Tendsto x atTop (nhds y) ∧
      IsStationaryPoint f y ∧ HasPositiveSemidefiniteHessianAt f y ∧
      (Set.Infinite {k : ℕ | ¬ HasPositiveSemidefiniteHessianAt f (x k)} →
        Module.End.HasEigenvalue (hessianAt f y).toLinearMap 0)) ↔
      Tendsto (fun k => (α k)^2 * (‖s k‖ + ‖d k‖^2)) atTop (nhds 0) := by
  constructor
  · rintro ⟨y,-,hx,-⟩
    exact (secondOrderStepRule_converges_iff_weight hD hC2 hK hS hSeq).mp ⟨y,hx⟩
  exact fun ht => secondOrderStepRule_scaled_of_steps hD hC2 hK hS hSeq hLeast hd hc hl
    ((secondOrderStepRule_weight_iff_steps hSeq).mp ht) hu

/-- Theorem 3.5.11 for scaled least-eigenvalue directions. This includes
the square-root scaling on page 163 with clipping at unit norm.
The first-order direction and both Wolfe inequalities are those of 3.5.10.
No geometric backtracking restriction or separation of critical values is needed. -/
theorem secondOrderStepRule_scaled_convergence
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α μ : ℕ → ℝ}
    {x₀ : Point} {ρ σ c C M : ℝ}
    (hD : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D)
    (hK : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hS : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (hSeq : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hα : ∀ k, α k ≤ M)
    (hLeast : ∀ k, IsLeast
      {v : ℝ | Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) v}
      (μ k))
    (hd : ∀ k, hessianAt f (x k) (d k) = μ k • d k)
    (hc : 0 < c)
    (hl : ∀ k, c * min 1 (max (-μ k) 0) ≤ ‖d k‖ ^ 2)
    (hu : ∀ k, ‖d k‖ ^ 2 ≤ C * max (-μ k) 0) :
    ∃ y ∈ negativeCurvatureLevelSet D f x₀, Tendsto x atTop (nhds y) ∧
      IsStationaryPoint f y ∧ HasPositiveSemidefiniteHessianAt f y ∧
      (Set.Infinite {k : ℕ | ¬ HasPositiveSemidefiniteHessianAt f (x k)} →
        Module.End.HasEigenvalue (hessianAt f y).toLinearMap 0) := by
  have hcurve : Tendsto (fun k => μ k * ‖d k‖ ^ 2) atTop (nhds 0) := by
    refine Tendsto.congr' ?_
      (negativeCurvatureDirection_hessianQuadratic_tendsto_zero hD hC2 hK hSeq)
    exact Eventually.of_forall fun k =>
      hessianQuadraticAt_eq_mul_normSq_of_eigenvector (hd k)
  obtain ⟨hd0, -⟩ :=
    NegativeCurvature.tendsto_zero_of_scaled_curvature hc hl hu hcurve
  have hb (k : ℕ) : ‖α k‖ ≤ M := by
    rw [Real.norm_of_nonneg (hSeq.step_size_pos k).le]
    exact hα k
  have hstep := NegativeCurvature.tendsto_increments_of_bounded_steps hSeq.step_eq hb
    (secondOrderStepRule_auxiliaryStep_tendsto_zero hD hC2 hK hSeq) hd0
  exact secondOrderStepRule_scaled_of_steps hD hC2 hK hS hSeq hLeast hd hc hl hstep hu

/-- An alternative to a uniform cap on the scalar steps. It suffices that
the objective decrease is little-o of the sum of the gradient norm and
the squared length of the curvature direction. -/
theorem secondOrderStepRule_scaled_of_decrease
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α μ : ℕ → ℝ}
    {x₀ : Point} {ρ σ c C : ℝ}
    (hD : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D)
    (hK : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hS : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (hSeq : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLeast : ∀ k, IsLeast
      {v : ℝ | Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) v}
      (μ k))
    (hd : ∀ k, hessianAt f (x k) (d k) = μ k • d k)
    (hc : 0 < c)
    (hl : ∀ k, c * min 1 (max (-μ k) 0) ≤ ‖d k‖ ^ 2)
    (hgap : ∀ e : ℝ, 0 < e → ∀ᶠ k in Filter.atTop,
      f (x k) - f (x (k+1)) ≤ e * (‖s k‖ + ‖d k‖^2))
    (hu : ∀ k, ‖d k‖ ^ 2 ≤ C * max (-μ k) 0) :
    ∃ y ∈ negativeCurvatureLevelSet D f x₀, Tendsto x atTop (nhds y) ∧
      IsStationaryPoint f y ∧ HasPositiveSemidefiniteHessianAt f y ∧
      (Set.Infinite {k : ℕ | ¬ HasPositiveSemidefiniteHessianAt f (x k)} →
        Module.End.HasEigenvalue (hessianAt f y).toLinearMap 0) := by
  apply (secondOrderStepRule_scaled_iff_weight hD hC2 hK hS hSeq hLeast hd hc hl hu).mpr
  let K := max 1 C
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hρ := hSeq.rho_mem_Ioo.1
  apply NegativeCurvature.weight_tendsto_of_decrease (α := α) (c := ρ/(4*K))
    (by positivity) (fun k => by positivity) _ hgap
  intro k
  have hl' : ‖d k‖^2 * ‖d k‖^2 ≤ K * (-(μ k * ‖d k‖^2)) := by
    rcases le_total 0 (-μ k) with hμ|hμ
    · have hb := hu k
      rw [max_eq_left hμ] at hb
      have hv := hb.trans (mul_le_mul_of_nonneg_right (show C ≤ K from le_max_right _ _) hμ)
      linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg ‖d k‖)]
    · have hb := hu k
      rw [max_eq_right hμ, mul_zero] at hb
      rw [le_antisymm hb (sq_nonneg _)]
      simp
  have hquad : (‖s k‖ + ‖d k‖^2)^2 ≤ 2*K*(2*‖s k‖^2 - μ k * ‖d k‖^2) := by
    linarith only [hl', sq_nonneg (‖s k‖ - ‖d k‖^2), sq_nonneg ‖s k‖,
      mul_le_mul_of_nonneg_right hK1 (sq_nonneg ‖s k‖)]
  have hg : inner ℝ (s k) (gradient f (x k)) = -‖s k‖^2 := by
    rw [hSeq.gradient_step, norm_neg, inner_neg_left, real_inner_self_eq_norm_sq]
  have ha := hSeq.sufficient_decrease k
  rw [negativeCurvatureInitialCurvature, hg,
    hessianQuadraticAt_eq_mul_normSq_of_eigenvector (hd k)] at ha
  apply (mul_le_mul_iff_right₀ (show 0 < 4*K by positivity)).mp
  rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (show 4*K ≠ 0 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hquad
    (show 0 ≤ ρ * (α k)^2 by positivity), mul_le_mul_of_nonneg_left ha hK0.le]

end
