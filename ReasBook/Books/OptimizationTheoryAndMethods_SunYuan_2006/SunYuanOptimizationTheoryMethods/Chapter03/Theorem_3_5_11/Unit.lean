/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Common
import ReasLib.Optimization.LineSearch.NegativeCurvature.QuadraticDisplacement
import ReasLib.Analysis.Normed.EigenvalueLimit

/-!
# Exact convergence criteria for the second-order step rule

The descent-pair sign and the negative-gradient choice prevent
cancellation of the linear and quadratic displacements. For unit
least-eigenvalue directions every accumulation point has a singular
positive semidefinite Hessian, irrespective of convergence of the run.
-/

noncomputable section

open Filter Topology Module.End

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

variable {D : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {x s d : ℕ → EuclideanSpace ℝ (Fin n)} {α μ : ℕ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {ρ σ : ℝ}

private theorem pair_right (h : IsBoundedNegativeCurvatureDirectionSequenceOn
    f D x₀ x s d α ρ σ) (k : ℕ) : 0 ≤ inner ℝ (d k) (s k) := by
  rw [h.gradient_step k, inner_neg_right, neg_nonneg]
  exact (h.descent_pair k).elim (fun hw => hw.inner_right_nonpos)
    (fun hw => hw.inner_right_nonpos)

theorem secondOrderStepRule_steps_iff_convergence
    (hD : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D)
    (hK : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hS : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (h : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    Tendsto (fun k => x (k+1) - x k) atTop (𝓝 0) ↔ ∃ z, Tendsto x atTop (𝓝 z) := by
  constructor
  · intro ht
    obtain ⟨z, -, hz⟩ := finiteCluster_tendsto_of_steps_tendsto_zero hK
      (secondOrderStepRule_iterates_memLevelSet h) hS
      (fun hφ hφx => accumulationPoint_stationaryPointsInLevelSet_of_secondOrderStepRule
        hD hC2 hK h hφ hφx) ht
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    simpa only [Function.comp_def, sub_self] using
      (hz.comp (tendsto_add_atTop_nat 1)).sub hz

/-- No bound on the scalar step sizes is assumed. -/
theorem secondOrderStepRule_converges_iff_displacements
    (hD : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D)
    (hK : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hS : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (h : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    (∃ z, Tendsto x atTop (𝓝 z)) ↔
      Tendsto (fun k => α k • d k) atTop (𝓝 0) ∧
      Tendsto (fun k => (α k)^2 • s k) atTop (𝓝 0) :=
  (secondOrderStepRule_steps_iff_convergence hD hC2 hK hS h).symm.trans
    (NegativeCurvature.increments_iff h.step_eq (fun k => (h.step_size_pos k).le) (pair_right h))

/-- A single scalar condition that covers arbitrary accepted step sizes. -/
theorem secondOrderStepRule_weight_iff_steps
    (h : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    Tendsto (fun k => (α k)^2 * (‖s k‖ + ‖d k‖^2)) atTop (𝓝 0) ↔
      Tendsto (fun k => x (k+1) - x k) atTop (𝓝 0) :=
  (NegativeCurvature.increments_iff_weight h.step_eq (fun k => (h.step_size_pos k).le)
    (pair_right h)).symm

/-- A computable necessary and sufficient condition for convergence.
The step sizes may be unbounded. -/
theorem secondOrderStepRule_converges_iff_weight
    (hD : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D)
    (hK : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hS : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (h : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    (∃ z, Tendsto x atTop (𝓝 z)) ↔
      Tendsto (fun k => (α k)^2 * (‖s k‖ + ‖d k‖^2)) atTop (𝓝 0) :=
  ((secondOrderStepRule_weight_iff_steps h).trans
    (secondOrderStepRule_steps_iff_convergence hD hC2 hK hS h)).symm

/-- The unit-direction variant converges precisely when the accepted scalar step tends to zero.
No hypothesis on backtracking, eigenvectors or separation is needed. -/
theorem secondOrderStepRule_unit_converges_iff
    (hD : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D)
    (hK : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hS : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (h : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    (∃ z, Tendsto x atTop (𝓝 z)) ↔ Tendsto α atTop (𝓝 0) := by
  have hs := h.toIsBoundedNegativeCurvatureDirectionSequenceOn
  exact (secondOrderStepRule_steps_iff_convergence hD hC2 hK hS hs).symm.trans
    (NegativeCurvature.unit_increments_iff h.step_eq (fun k => (h.step_size_pos k).le)
      (pair_right hs) h.direction_unit (secondOrderStepRule_auxiliaryStep_tendsto_zero
        hD hC2 hK hs))

/-- For unit least eigenvectors, the second-order conclusions already hold on any convergent
subsequence. In particular, neither finiteness of the stationary set nor an extra condition
on negative curvature at infinitely many iterates is needed. -/
theorem secondOrderStepRule_unit_cluster
    (hD : IsOpen D) (hC2 : ContDiffOn ℝ 2 f D)
    (hK : IsCompact (negativeCurvatureLevelSet D f x₀))
    (h : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLeast : ∀ k, IsLeast
      {v : ℝ | HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) v} (μ k))
    (hd : ∀ k, hessianAt f (x k) (d k) = μ k • d k)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : Point} (hx : Tendsto (x ∘ φ) atTop (𝓝 z)) :
    z ∈ negativeCurvatureLevelSet D f x₀ ∧ IsStationaryPoint f z ∧
      HasPositiveSemidefiniteHessianAt f z ∧ HasEigenvalue (hessianAt f z).toLinearMap 0 := by
  have hs := h.toIsBoundedNegativeCurvatureDirectionSequenceOn
  have hz := accumulationPoint_stationaryPointsInLevelSet_of_secondOrderStepRule
    hD hC2 hK hs hφ hx
  have ht := leastEigenvalue_tendsto_zero_of_secondOrderStepRule hD hC2 hK h hd
  refine ⟨hz.1, hz.2, ?_, ?_⟩
  · exact secondOrderStepRule_clusterPoint_hasPositiveSemidefiniteHessian_of_eventually_gt
      hD hC2 hK hs hLeast (fun _ hb => ht.eventually (lt_mem_nhds hb)) hφ hx
  · have hH : ContinuousAt (hessianAt f) z :=
      continuousAt_gradientFDeriv_of_contDiffOn f hD hC2 hz.1.1
    exact HasEigenvalue.of_tendsto_of_compact_sphere
      (isCompact_sphere _ _) (hH.tendsto.comp hx) (ht.comp hφ.tendsto_atTop)
      (fun j => (secondOrderStepRuleLeastEigenvalueIsLeastHessianAt hLeast (φ j)).1)

end
