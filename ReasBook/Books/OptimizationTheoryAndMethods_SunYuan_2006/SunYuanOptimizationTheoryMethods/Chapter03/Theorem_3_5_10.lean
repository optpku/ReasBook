/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_9
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_10.StepConditions
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open Filter
open scoped Topology

section NegativeCurvatureDirectionMethod

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The ray step (3.5.50) with the two Wolfe tests (3.5.51) and (3.5.52).
No normalization convention is imposed on either direction. -/
structure SecondOrderWolfeRun
    (f : E → ℝ) (D : Set E) (x₀ : E) (x s d : ℕ → E) (α : ℕ → ℝ)
    (ρ σ : ℝ) : Prop where
  start_eq : x 0 = x₀
  mem_domain : ∀ k, x k ∈ D
  rho_mem_Ioo : ρ ∈ Set.Ioo (0 : ℝ) 1
  sigma_mem_Ioo : σ ∈ Set.Ioo (0 : ℝ) 1
  step_size_pos : ∀ k, 0 < α k
  step_eq : ∀ k, x (k + 1) = negativeCurvatureSearchPath (x k) (s k) (d k) (α k)
  descent_pair : ∀ k, IsDescentPairAt f (x k) (s k) (d k)
  sufficient_decrease :
    ∀ k, f (x (k + 1)) ≤ f (x k) + (ρ / 2) * (α k)^2 *
      negativeCurvatureInitialCurvature f (x k) (s k) (d k)
  curvature_condition :
    ∀ k, σ * (inner ℝ (d k) (gradient f (x k)) +
          α k * negativeCurvatureInitialCurvature f (x k) (s k) (d k)) ≤
        negativeCurvaturePathSlope f (x k) (s k) (d k) (α k)

/-- The uniform remainder estimate in 3.5.10 uses bounded search pairs.
Neither component is required to be a unit vector or a negative gradient. -/
structure BoundedWolfePairSequence
    (f : E → ℝ) (D : Set E) (x₀ : E) (x s d : ℕ → E) (α : ℕ → ℝ)
    (ρ σ : ℝ) : Prop extends SecondOrderWolfeRun f D x₀ x s d α ρ σ where
  step_bound : ∃ R ≥ 0, ∀ k, ‖s k‖ ≤ R
  direction_bound : ∃ R ≥ 1, ∀ k, ‖d k‖ ≤ R

/-- Helper for Chapter03 Theorem 3.5.10: every initial-curvature coefficient
`2 * ⟪s_k, ∇f(x_k)⟫ + d_kᵀ G_k d_k` is nonpositive because `(s_k, d_k)` is a descent pair. -/
private lemma negativeCurvatureInitialCurvature_nonpos
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hSeq : SecondOrderWolfeRun f D x₀ x s d α ρ σ)
    (k : ℕ) :
    negativeCurvatureInitialCurvature f (x k) (s k) (d k) ≤ 0 := by
  -- Expand the owner once and use the sign information recorded in the descent-pair hypothesis.
  have hleft :
      inner ℝ (s k) (gradient f (x k)) ≤ 0 :=
    IsDescentPairAt.inner_left_nonpos (hSeq.descent_pair k)
  have hcurv :
      hessianQuadraticAt f (x k) (d k) ≤ 0 :=
    IsDescentPairAt.hessianQuadratic_nonpos (hSeq.descent_pair k)
  dsimp [negativeCurvatureInitialCurvature]
  linarith

/-- Helper for Chapter03 Theorem 3.5.10: the sufficient-decrease inequality forces the objective
sequence `f (x k)` to be nonincreasing. -/
private lemma negativeCurvatureObjectiveStep_le
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hSeq : SecondOrderWolfeRun f D x₀ x s d α ρ σ)
    (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) := by
  -- The accepted step adds a nonnegative scalar multiple of a nonpositive coefficient.
  have hscale_nonneg : 0 ≤ (ρ / 2) * (α k) ^ (2 : ℕ) := by
    have hρ_nonneg : 0 ≤ ρ := hSeq.rho_mem_Ioo.1.le
    positivity
  have hdrop_nonpos :
      (ρ / 2) * (α k) ^ (2 : ℕ) *
          negativeCurvatureInitialCurvature f (x k) (s k) (d k) ≤
        0 := by
    exact mul_nonpos_of_nonneg_of_nonpos hscale_nonneg
      (negativeCurvatureInitialCurvature_nonpos hSeq k)
  linarith [hSeq.sufficient_decrease k]

/-- Helper for Chapter03 Theorem 3.5.10: the sufficient-decrease monotonicity keeps every iterate
inside the compact level set `negativeCurvatureLevelSet D f x₀`. -/
private lemma negativeCurvatureIterates_memLevelSet
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hSeq : SecondOrderWolfeRun f D x₀ x s d α ρ σ) :
    ∀ k, x k ∈ negativeCurvatureLevelSet D f x₀ := by
  intro k
  induction k with
  | zero =>
      -- The initial iterate is exactly `x₀`.
      refine ⟨hSeq.mem_domain 0, ?_⟩
      simp [hSeq.start_eq]
  | succ k hk =>
      -- One-step objective decrease propagates the level-set inequality.
      refine ⟨hSeq.mem_domain (k + 1), ?_⟩
      exact le_trans (negativeCurvatureObjectiveStep_le hSeq k) hk.2

/-- Helper for Chapter03 Theorem 3.5.10: the objective values form an antitone sequence. -/
private lemma negativeCurvatureObjectiveAntitone
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ) :
    Antitone (fun k : ℕ ↦ f (x k)) := by
  -- One-step descent upgrades to antitonicity on `ℕ`.
  refine antitone_nat_of_succ_le fun k ↦ ?_
  exact negativeCurvatureObjectiveStep_le hSeq.toSecondOrderWolfeRun k

/-- Helper for Chapter03 Theorem 3.5.10: compactness of the level set prevents the objective
sequence from tending to `-∞`. -/
private lemma negativeCurvatureObjective_not_tendsto_atBot
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ) :
    ¬ Tendsto (fun k : ℕ ↦ f (x k)) atTop atBot := by
  have hcont_D : ContinuousOn f D := hC2.continuousOn
  have hcont_level : ContinuousOn f (negativeCurvatureLevelSet D f x₀) := by
    -- Restrict the ambient continuity from `D` to the compact level set.
    exact ContinuousOn.mono hcont_D fun _ hx ↦ hx.1
  rcases IsCompact.bddBelow_image hLevelCompact hcont_level with ⟨m, hm⟩
  intro hbot
  rw [tendsto_atTop_atBot] at hbot
  rcases hbot (m - 1) with ⟨N, hN⟩
  have hmemN : x N ∈ negativeCurvatureLevelSet D f x₀ :=
    negativeCurvatureIterates_memLevelSet hSeq.toSecondOrderWolfeRun N
  have hmN : m ≤ f (x N) := hm ⟨x N, hmemN, rfl⟩
  have hbotN : f (x N) ≤ m - 1 := hN N le_rfl
  linarith

/-- Helper for Chapter03 Theorem 3.5.10: the monotone objective gaps
`f (x k) - f (x (k + 1))` converge to `0`. -/
private lemma negativeCurvatureObjectiveGap_tendsto_zero
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ) :
    Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) := by
  have hAntitone :
      Antitone (fun k : ℕ ↦ f (x k)) :=
    negativeCurvatureObjectiveAntitone hSeq
  rcases tendsto_atTop_of_antitone hAntitone with hbot | ⟨l, hl⟩
  · exact False.elim <|
      negativeCurvatureObjective_not_tendsto_atBot hC2 hLevelCompact hSeq hbot
  · have hl_shift : Tendsto (fun k : ℕ ↦ f (x (k + 1))) atTop (𝓝 l) :=
      hl.comp (tendsto_add_atTop_nat 1)
    -- Subtracting the shifted convergent tail yields the vanishing objective gap.
    simpa using hl.sub hl_shift

/-- Helper for Chapter03 Theorem 3.5.10: the `C²` hypothesis makes `gradient f` continuous on the
open domain `D`. -/
private lemma negativeCurvatureGradient_continuousOn
    {D : Set E} {f : E → ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D) :
    ContinuousOn (gradient f) D := by
  have hC1fderiv : ContDiffOn ℝ 1 (fderiv ℝ f) D := by
    -- Differentiate the `C²` objective once on the open domain.
    simpa using hC2.fderiv_of_isOpen hD (by norm_num)
  have hC1grad : ContDiffOn ℝ 1 (gradient f) D := by
    -- Rewrite the gradient as the Riesz representative of `fderiv`.
    change ContDiffOn ℝ 1
      (fun z ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f z)) D
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn hC1fderiv
  exact hC1grad.continuousOn

private lemma boundedWolfe_of_gradient
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    BoundedWolfePairSequence f D x₀ x s d α ρ σ := by
  have h : SecondOrderWolfeRun f D x₀ x s d α ρ σ :=
    ⟨hSeq.start_eq, hSeq.mem_domain,
      ⟨hSeq.rho_mem_Ioo.1, hSeq.rho_mem_Ioo.2.trans (by norm_num)⟩,
      hSeq.sigma_mem_Ioo, hSeq.step_size_pos, hSeq.step_eq, hSeq.descent_pair,
      hSeq.sufficient_decrease, hSeq.curvature_condition⟩
  refine ⟨h, ?_, 1, le_rfl, hSeq.direction_bound⟩
  have hGradCont :
      ContinuousOn (gradient f) (negativeCurvatureLevelSet D f x₀) := by
    exact
      (negativeCurvatureGradient_continuousOn hD hC2).mono fun _ hx ↦ hx.1
  rcases hLevelCompact.exists_bound_of_continuousOn hGradCont with ⟨Rs, hRs⟩
  refine ⟨max Rs 0, le_max_right _ _, ?_⟩
  intro k
  have hk_level : x k ∈ negativeCurvatureLevelSet D f x₀ :=
    negativeCurvatureIterates_memLevelSet h k
  calc
    ‖s k‖ = ‖gradient f (x k)‖ := by
      rw [hSeq.gradient_step k]
      simp
    _ ≤ Rs := hRs _ hk_level
    _ ≤ max Rs 0 := le_max_left _ _

/-- Helper for Chapter03 Theorem 3.5.10: if a positive multiple of `u k ^ 2` is dominated by a
null sequence, then `u k → 0`. -/
private theorem tendstoZeroOfMulSqLeOfTendstoZero
    {a : ℝ} (ha : 0 < a) {u v : ℕ → ℝ}
    (hbound : ∀ k, a * u k ^ 2 ≤ v k)
    (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  -- First squeeze the scaled square to zero.
  have hau_sq : Tendsto (fun k ↦ a * u k ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero ?_ hbound hv
    intro k
    positivity
  have hu_sq : Tendsto (fun k ↦ u k ^ 2) atTop (𝓝 0) := by
    -- Divide by the fixed positive scalar `a`.
    simpa [one_div, ha.ne', mul_assoc] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 1 / a) atTop (𝓝 (1 / a))).mul hau_sq)
  have hu_abs : Tendsto (fun k ↦ |u k|) atTop (𝓝 0) := by
    -- Taking square roots turns the vanishing squares into vanishing absolute values.
    simpa [Real.sqrt_sq_eq_abs] using Filter.Tendsto.sqrt hu_sq
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 hu_abs

/-- Helper for Chapter03 Theorem 3.5.10: one uniform small step size keeps every quadratic trial
segment inside `D` and keeps the perturbed directions `d k + a • s k` uniformly bounded. -/
private lemma negativeCurvature_smallStepControl
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hD : IsOpen D)
    (_hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ) :
    ∃ δ > 0, ∃ R ≥ 0, ∀ k {a : ℝ}, 0 ≤ a → a ≤ δ →
      segment ℝ (x k) (negativeCurvatureSearchPath (x k) (s k) (d k) a) ⊆ D ∧
        ‖d k + a • s k‖ ≤ R := by
  have hlevel_subset :
      negativeCurvatureLevelSet D f x₀ ⊆ D := fun _ hx ↦ hx.1
  obtain ⟨δ₀, hδ₀_pos, hδ₀_subset⟩ :=
    hLevelCompact.exists_cthickening_subset_open hD hlevel_subset
  obtain ⟨Rs, hRs_nonneg, hRs⟩ :=
    hSeq.step_bound
  obtain ⟨L, hL, hdir⟩ := hSeq.direction_bound
  let R : ℝ := max 1 (L + Rs)
  let δ : ℝ := min 1 (δ₀ / R)
  have hR_pos : 0 < R := by
    dsimp [R]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 (L + Rs))
  have hR_nonneg : 0 ≤ R := hR_pos.le
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min zero_lt_one (div_pos hδ₀_pos hR_pos)
  have hδ_le_one : δ ≤ 1 := by
    dsimp [δ]
    exact min_le_left _ _
  have hδ_mul_R_le : δ * R ≤ δ₀ := by
    have hδ_le : δ ≤ δ₀ / R := by
      dsimp [δ]
      exact min_le_right _ _
    exact (le_div_iff₀ hR_pos).1 hδ_le
  refine ⟨δ, hδ_pos, R, hR_nonneg, ?_⟩
  intro k a ha_nonneg ha_le
  have hk_level :
      x k ∈ negativeCurvatureLevelSet D f x₀ :=
    negativeCurvatureIterates_memLevelSet hSeq.toSecondOrderWolfeRun k
  have hd_norm : ‖d k‖ ≤ L := hdir k
  have hs_norm : ‖s k‖ ≤ Rs := hRs k
  have hvec_bound :
      ‖d k + a • s k‖ ≤ R := by
    calc
      ‖d k + a • s k‖ ≤ ‖d k‖ + ‖a • s k‖ := norm_add_le _ _
      _ = ‖d k‖ + a * ‖s k‖ := by rw [norm_smul, Real.norm_of_nonneg ha_nonneg]
      _ ≤ L + a * Rs := by
            gcongr
      _ ≤ L + Rs := by
            have hm : a * Rs ≤ 1 * Rs :=
              mul_le_mul_of_nonneg_right (le_trans ha_le hδ_le_one) hRs_nonneg
            linarith
      _ ≤ R := by
            dsimp [R]
            exact le_max_right _ _
  have hstep_norm :
      ‖negativeCurvatureSearchPath (x k) (s k) (d k) a - x k‖ ≤ δ₀ := by
    calc
      ‖negativeCurvatureSearchPath (x k) (s k) (d k) a - x k‖
          = ‖a • (d k + a • s k)‖ := by
              rw [negativeCurvature_searchPath_eq_add_smul_perturbedDirection]
              simp
      _ = a * ‖d k + a • s k‖ := by rw [norm_smul, Real.norm_of_nonneg ha_nonneg]
      _ ≤ a * R := mul_le_mul_of_nonneg_left hvec_bound ha_nonneg
      _ ≤ δ * R := mul_le_mul_of_nonneg_right ha_le hR_nonneg
      _ ≤ δ₀ := hδ_mul_R_le
  constructor
  · -- The entire short segment stays inside the open domain around the compact level set.
    intro y hy
    have hy_ball : y ∈ Metric.closedBall (x k) δ₀ := by
      rw [Metric.mem_closedBall]
      simpa [dist_eq_norm] using (norm_sub_le_of_mem_segment hy).trans hstep_norm
    exact hδ₀_subset <| Metric.closedBall_subset_cthickening hk_level δ₀ hy_ball
  · -- The perturbed directions stay in one fixed closed ball.
    exact hvec_bound

/-- Helper for Chapter03 Theorem 3.5.10: the gradient increment along the quadratic search path is
uniformly first-order linearized by the frozen Hessian at the base point. -/
private lemma negativeCurvatureGradientPathRemainder_small
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ) :
    ∀ ε > 0, ∃ δ > 0, ∀ k {a : ℝ}, 0 < a → a ≤ δ →
      ‖gradient f (negativeCurvatureSearchPath (x k) (s k) (d k) a) - gradient f (x k) -
          (fderiv ℝ (gradient f) (x k)) (a • (d k + a • s k))‖ ≤
        ε * a := by
  have hC1fderiv : ContDiffOn ℝ 1 (fderiv ℝ f) D := by
    -- Differentiate the `C²` objective once on the open domain.
    simpa using hC2.fderiv_of_isOpen hD (by norm_num)
  have hC1grad : ContDiffOn ℝ 1 (gradient f) D := by
    -- Rewrite the gradient via the Riesz identification so that `ContDiffOn` applies directly.
    change ContDiffOn ℝ 1
      (fun z ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f z)) D
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn hC1fderiv
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, R, hR_nonneg, hstep⟩ :=
    negativeCurvature_smallStepControl hD hC2 hLevelCompact hSeq
  let η : ℝ := ε / (R + 1)
  have hR_add_pos : 0 < R + 1 := by linarith
  have hη_pos : 0 < η := by
    dsimp [η]
    exact div_pos hε hR_add_pos
  obtain ⟨δ₁, hδ₁_pos, hnear⟩ :=
    negativeCurvature_hessianField_near_levelSet
      (D := D) (f := f) (x₀ := x₀) hD hC2 hLevelCompact η hη_pos
  let δ : ℝ := min δ₀ (δ₁ / (R + 1))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min hδ₀_pos (div_pos hδ₁_pos hR_add_pos)
  refine ⟨δ, hδ_pos, ?_⟩
  intro k a ha ha_le
  let y : E := negativeCurvatureSearchPath (x k) (s k) (d k) a
  let v : E := d k + a • s k
  let Hx : E →L[ℝ] E := fderiv ℝ (gradient f) (x k)
  have ha_nonneg : 0 ≤ a := ha.le
  have ha_le_δ₀ : a ≤ δ₀ := by
    exact le_trans ha_le (min_le_left _ _)
  have ha_le_δ₁ : a ≤ δ₁ / (R + 1) := by
    exact le_trans ha_le (min_le_right _ _)
  rcases hstep k ha_nonneg ha_le_δ₀ with ⟨hsegment, hv_bound⟩
  have hk_level :
      x k ∈ negativeCurvatureLevelSet D f x₀ :=
    negativeCurvatureIterates_memLevelSet hSeq.toSecondOrderWolfeRun k
  have hy_sub : y - x k = a • v := by
    dsimp [y, v]
    rw [negativeCurvature_searchPath_eq_add_smul_perturbedDirection]
    abel_nf
  have hpointDist :
      ∀ z ∈ segment ℝ (x k) y, dist z (x k) ≤ δ₁ := by
    intro z hz
    calc
      dist z (x k) = ‖z - x k‖ := by rw [dist_eq_norm]
      _ ≤ ‖y - x k‖ := by
            simpa [sub_eq_add_neg] using norm_sub_le_of_mem_segment hz
      _ = ‖a • v‖ := by rw [hy_sub]
      _ = a * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ha_nonneg]
      _ ≤ a * (R + 1) := by
            have hv_bound' : ‖v‖ ≤ R + 1 := by linarith
            exact mul_le_mul_of_nonneg_left hv_bound' ha_nonneg
      _ ≤ (δ₁ / (R + 1)) * (R + 1) := by
            have hmul :
                a * (R + 1) ≤ (δ₁ / (R + 1)) * (R + 1) :=
              mul_le_mul_of_nonneg_right ha_le_δ₁ hR_add_pos.le
            exact hmul
      _ = δ₁ := by
            field_simp [hR_add_pos.ne']
  have hdiff_bound :
      ∀ z ∈ segment ℝ (x k) y, ‖fderiv ℝ (gradient f) z - Hx‖ ≤ η := by
    intro z hz
    exact hnear hk_level (hpointDist z hz)
  have hmv :
      ‖gradient f y - gradient f (x k) - Hx (y - x k)‖ ≤ η * ‖y - x k‖ := by
    -- Apply the mean value inequality on the short segment with the frozen Hessian `Hx`.
    have hGradDiff : DifferentiableOn ℝ (gradient f) D := hC1grad.differentiableOn_one
    exact (convex_segment (x k) y).norm_image_sub_le_of_norm_fderiv_le'
      (f := gradient f) (φ := Hx)
      (fun z hz ↦
        (hGradDiff z (hsegment hz)).differentiableAt (hD.mem_nhds (hsegment hz)))
      hdiff_bound
      (left_mem_segment (𝕜 := ℝ) (x k) y)
      (right_mem_segment (𝕜 := ℝ) (x k) y)
  calc
    ‖gradient f y - gradient f (x k) - Hx (a • v)‖
        = ‖gradient f y - gradient f (x k) - Hx (y - x k)‖ := by rw [hy_sub]
    _ ≤ η * ‖y - x k‖ := hmv
    _ = η * ‖a • v‖ := by rw [hy_sub]
    _ = η * (a * ‖v‖) := by rw [norm_smul, Real.norm_of_nonneg ha_nonneg]
    _ ≤ η * (a * (R + 1)) := by
          have hv_bound' : ‖v‖ ≤ R + 1 := by linarith
          have hmul : a * ‖v‖ ≤ a * (R + 1) :=
            mul_le_mul_of_nonneg_left hv_bound' ha_nonneg
          exact mul_le_mul_of_nonneg_left hmul hη_pos.le
    _ = ε * a := by
          dsimp [η]
          field_simp [hR_add_pos.ne']

/-- Helper for Chapter03 Theorem 3.5.10: the path-slope owner
`negativeCurvaturePathSlope` admits a uniform `O(a)` linearization on the compact level set. -/
private lemma negativeCurvaturePathSlope_uniformLinearization
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ) :
    ∀ ε > 0, ∃ δ > 0, ∀ k {a : ℝ}, 0 < a → a ≤ δ →
      |negativeCurvaturePathSlope f (x k) (s k) (d k) a -
          negativeCurvaturePathSlope f (x k) (s k) (d k) 0 -
          a * negativeCurvatureInitialCurvature f (x k) (s k) (d k)| ≤
        ε * a := by
  intro ε hε
  obtain ⟨Rs, hRs_nonneg, hRs⟩ :=
    hSeq.step_bound
  obtain ⟨L, hL, hdir⟩ := hSeq.direction_bound
  have hLpos := zero_lt_one.trans_le hL
  obtain ⟨M, hM_nonneg, hM_bound⟩ :=
    negativeCurvature_hessian_bound_on_levelSet
      (D := D) (f := f) (x₀ := x₀) hD hC2 hLevelCompact
  obtain ⟨δStep, hδStep_pos, R, hR_nonneg, hstep⟩ :=
    negativeCurvature_smallStepControl hD hC2 hLevelCompact hSeq
  obtain ⟨δRem, hδRem_pos, hRem⟩ :=
    negativeCurvatureGradientPathRemainder_small
      hD hC2 hLevelCompact hSeq (ε / 2 / L) (by positivity)
  let C : ℝ := L * (M * Rs) + (Rs * ε + 2 * Rs * M * R)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  let δQuad : ℝ := min 1 (ε / (2 * (C + 1)))
  have hC_add_pos : 0 < C + 1 := by linarith
  have hδQuad_pos : 0 < δQuad := by
    dsimp [δQuad]
    exact lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨min δRem (min δStep δQuad), lt_min hδRem_pos (lt_min hδStep_pos hδQuad_pos), ?_⟩
  intro k a ha ha_le
  let y : E := negativeCurvatureSearchPath (x k) (s k) (d k) a
  let v : E := d k + a • s k
  let Hx : E →L[ℝ] E := fderiv ℝ (gradient f) (x k)
  have ha_nonneg : 0 ≤ a := ha.le
  have ha_le_δRem : a ≤ δRem := by
    exact le_trans ha_le (min_le_left _ _)
  have ha_le_δStep : a ≤ δStep := by
    exact le_trans ha_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have ha_le_δQuad : a ≤ δQuad := by
    exact le_trans ha_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have ha_le_one : a ≤ 1 := by
    exact le_trans ha_le_δQuad (min_le_left _ _)
  have ha_le_ratio : a ≤ ε / (2 * (C + 1)) := by
    exact le_trans ha_le_δQuad (min_le_right _ _)
  rcases hstep k ha_nonneg ha_le_δStep with ⟨_, hv_bound⟩
  have hk_level :
      x k ∈ negativeCurvatureLevelSet D f x₀ :=
    negativeCurvatureIterates_memLevelSet hSeq.toSecondOrderWolfeRun k
  have hHx_bound : ‖Hx‖ ≤ M := hM_bound hk_level
  have hRemSmall :
      ‖gradient f y - gradient f (x k) - Hx (a • v)‖ ≤ (ε / 2 / L) * a :=
    hRem k ha ha_le_δRem
  have hRemBound :
      ‖gradient f y - gradient f (x k) - Hx (a • v)‖ ≤ (ε / 2) * a :=
    hRemSmall.trans (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) hL) ha.le)
  have hd_norm : ‖d k‖ ≤ L := hdir k
  have hBaseExpand :
      inner ℝ (d k) (Hx (a • v)) - a * hessianQuadraticAt f (x k) (d k) =
        a ^ (2 : ℕ) * inner ℝ (d k) (Hx (s k)) := by
    -- Expand the frozen Hessian contribution once at the owner level.
    dsimp [v, Hx, hessianQuadraticAt, hessianAt]
    simp [map_add, map_smul, inner_add_right, inner_smul_right]
    ring
  have hDiffNorm :
      ‖gradient f y - gradient f (x k)‖ ≤ ((ε / 2) + M * R) * a := by
    -- Split the increment into the frozen linear part plus the remainder.
    calc
      ‖gradient f y - gradient f (x k)‖
          = ‖(gradient f y - gradient f (x k) - Hx (a • v)) + Hx (a • v)‖ := by
              abel
      _ ≤ ‖gradient f y - gradient f (x k) - Hx (a • v)‖ + ‖Hx (a • v)‖ := norm_add_le _ _
      _ ≤ (ε / 2) * a + ‖Hx (a • v)‖ := by
            gcongr
      _ ≤ (ε / 2) * a + ‖Hx‖ * ‖a • v‖ := by
            have hOp := Hx.le_opNorm (a • v)
            linarith
      _ = (ε / 2) * a + ‖Hx‖ * (a * ‖v‖) := by
            rw [norm_smul, Real.norm_of_nonneg ha_nonneg]
      _ ≤ (ε / 2) * a + M * (a * R) := by
            have hmul₁ : ‖Hx‖ * (a * ‖v‖) ≤ M * (a * ‖v‖) :=
              mul_le_mul_of_nonneg_right hHx_bound (by positivity)
            have hmul₂ : M * (a * ‖v‖) ≤ M * (a * R) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hv_bound ha_nonneg)
                hM_nonneg
            linarith
      _ = ((ε / 2) + M * R) * a := by
            nlinarith
  have hTerm1 :
      |inner ℝ (d k) (gradient f y - gradient f (x k) - Hx (a • v))| ≤ (ε / 2) * a := by
    calc
      |inner ℝ (d k) (gradient f y - gradient f (x k) - Hx (a • v))|
          ≤ ‖d k‖ * ‖gradient f y - gradient f (x k) - Hx (a • v)‖ := by
              simpa [Real.norm_eq_abs] using
                norm_inner_le_norm (𝕜 := ℝ) (d k)
                  (gradient f y - gradient f (x k) - Hx (a • v))
      _ ≤ L * ((ε / 2 / L) * a) := mul_le_mul hd_norm hRemSmall (norm_nonneg _) hLpos.le
      _ = (ε / 2) * a := by field_simp
  have hHxStepBound : ‖Hx (s k)‖ ≤ M * Rs := by
    exact le_trans (Hx.le_opNorm (s k))
      (mul_le_mul hHx_bound (hRs k) (norm_nonneg _) hM_nonneg)
  have hTerm2 :
      |a ^ (2 : ℕ) * inner ℝ (d k) (Hx (s k))| ≤ (L * (M * Rs)) * a ^ (2 : ℕ) := by
    calc
      |a ^ (2 : ℕ) * inner ℝ (d k) (Hx (s k))|
          = a ^ (2 : ℕ) * |inner ℝ (d k) (Hx (s k))| := by
              rw [abs_mul, abs_of_nonneg (pow_two_nonneg a)]
      _ ≤ a ^ (2 : ℕ) * (‖d k‖ * ‖Hx (s k)‖) := by
            gcongr
            simpa [Real.norm_eq_abs] using
              norm_inner_le_norm (𝕜 := ℝ) (d k) (Hx (s k))
      _ ≤ a ^ (2 : ℕ) * (L * (M * Rs)) := by gcongr
      _ = (L * (M * Rs)) * a ^ (2 : ℕ) := by ring
  have hTerm3 :
      |2 * a * inner ℝ (s k) (gradient f y - gradient f (x k))| ≤
        (Rs * ε + 2 * Rs * M * R) * a ^ (2 : ℕ) := by
    have hProdBound :
        ‖s k‖ * ‖gradient f y - gradient f (x k)‖ ≤
          Rs * (((ε / 2) + M * R) * a) := by
      exact mul_le_mul (hRs k) hDiffNorm (norm_nonneg _) hRs_nonneg
    calc
      |2 * a * inner ℝ (s k) (gradient f y - gradient f (x k))|
          = (2 * a) * |inner ℝ (s k) (gradient f y - gradient f (x k))| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg ha_nonneg]
      _ ≤ (2 * a) * (‖s k‖ * ‖gradient f y - gradient f (x k)‖) := by
            gcongr
            simpa [Real.norm_eq_abs] using
              norm_inner_le_norm (𝕜 := ℝ) (s k) (gradient f y - gradient f (x k))
      _ ≤ (2 * a) * (Rs * (((ε / 2) + M * R) * a)) := by
            exact mul_le_mul_of_nonneg_left hProdBound (by positivity)
      _ = (Rs * ε + 2 * Rs * M * R) * a ^ (2 : ℕ) := by
            ring
  have hQuadraticSmall :
      C * a ^ (2 : ℕ) ≤ (ε / 2) * a := by
    have hsq_le : a ^ (2 : ℕ) ≤ (ε / (2 * (C + 1))) * a := by
      nlinarith [ha.le, ha_le_ratio]
    calc
      C * a ^ (2 : ℕ) ≤ (C + 1) * a ^ (2 : ℕ) := by
            gcongr
            linarith
      _ ≤ (C + 1) * ((ε / (2 * (C + 1))) * a) := by
            gcongr
      _ = (ε / 2) * a := by
            have hratio : (C + 1) * (ε / (2 * (C + 1))) = ε / 2 := by
              field_simp [hC_add_pos.ne']
            nlinarith [hratio]
  have hDefectDecomp :
      negativeCurvaturePathSlope f (x k) (s k) (d k) a -
          negativeCurvaturePathSlope f (x k) (s k) (d k) 0 -
          a * negativeCurvatureInitialCurvature f (x k) (s k) (d k)
        =
      inner ℝ (d k) (gradient f y - gradient f (x k) - Hx (a • v)) +
        a ^ (2 : ℕ) * inner ℝ (d k) (Hx (s k)) +
        2 * a * inner ℝ (s k) (gradient f y - gradient f (x k)) := by
    -- Route correction: freeze the Hessian at the base point and isolate the quadratic leftovers.
    calc
      negativeCurvaturePathSlope f (x k) (s k) (d k) a -
          negativeCurvaturePathSlope f (x k) (s k) (d k) 0 -
          a * negativeCurvatureInitialCurvature f (x k) (s k) (d k)
          =
        inner ℝ (d k) (gradient f y - gradient f (x k) - Hx (a • v)) +
          (inner ℝ (d k) (Hx (a • v)) - a * hessianQuadraticAt f (x k) (d k)) +
          2 * a * inner ℝ (s k) (gradient f y - gradient f (x k)) := by
            dsimp [negativeCurvaturePathSlope, negativeCurvatureInitialCurvature,
              negativeCurvatureSearchPath, y, Hx]
            simp [inner_sub_right]
            ring
      _ =
        inner ℝ (d k) (gradient f y - gradient f (x k) - Hx (a • v)) +
          a ^ (2 : ℕ) * inner ℝ (d k) (Hx (s k)) +
          2 * a * inner ℝ (s k) (gradient f y - gradient f (x k)) := by
            rw [hBaseExpand]
  calc
    |negativeCurvaturePathSlope f (x k) (s k) (d k) a -
        negativeCurvaturePathSlope f (x k) (s k) (d k) 0 -
        a * negativeCurvatureInitialCurvature f (x k) (s k) (d k)|
        ≤
      |inner ℝ (d k) (gradient f y - gradient f (x k) - Hx (a • v))| +
        |a ^ (2 : ℕ) * inner ℝ (d k) (Hx (s k))| +
        |2 * a * inner ℝ (s k) (gradient f y - gradient f (x k))| := by
            rw [hDefectDecomp]
            exact le_trans (abs_add_le _ _)
              (by gcongr; exact abs_add_le _ _)
    _ ≤ (ε / 2) * a + C * a ^ (2 : ℕ) := by
          dsimp [C]
          linarith [hTerm1, hTerm2, hTerm3]
    _ ≤ (ε / 2) * a + (ε / 2) * a := by
          gcongr
    _ = ε * a := by ring

/-- Helper for Chapter03 Theorem 3.5.10: the sufficient-decrease estimate forces the scaled
quantity `(α k)^2 * (-negativeCurvatureInitialCurvature ...)` to converge to `0`. -/
private lemma scaledInitialCurvature_tendsto_zero
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ) :
    Tendsto
      (fun k ↦ (α k) ^ (2 : ℕ) *
        (-negativeCurvatureInitialCurvature f (x k) (s k) (d k)))
      atTop (𝓝 0) := by
  have hGap :
      Tendsto (fun k ↦ f (x k) - f (x (k + 1))) atTop (𝓝 0) :=
    negativeCurvatureObjectiveGap_tendsto_zero hC2 hLevelCompact hSeq
  have hρ_pos : 0 < ρ := hSeq.rho_mem_Ioo.1
  have hScaled_nonneg :
      ∀ k,
        0 ≤ (α k) ^ (2 : ℕ) *
          (-negativeCurvatureInitialCurvature f (x k) (s k) (d k)) := by
    intro k
    have hnonpos :
        negativeCurvatureInitialCurvature f (x k) (s k) (d k) ≤ 0 :=
      negativeCurvatureInitialCurvature_nonpos hSeq.toSecondOrderWolfeRun k
    have hneg_nonneg :
        0 ≤ -negativeCurvatureInitialCurvature f (x k) (s k) (d k) := by
      linarith
    exact mul_nonneg (sq_nonneg (α k)) hneg_nonneg
  have hScaled_le :
      ∀ k,
        (α k) ^ (2 : ℕ) *
            (-negativeCurvatureInitialCurvature f (x k) (s k) (d k)) ≤
          (2 / ρ) * (f (x k) - f (x (k + 1))) := by
    intro k
    have hdrop :
        (ρ / 2) * ((α k) ^ (2 : ℕ) *
            (-negativeCurvatureInitialCurvature f (x k) (s k) (d k))) ≤
          f (x k) - f (x (k + 1)) := by
      have hstep := hSeq.sufficient_decrease k
      linarith
    have hρu :
        ρ * ((α k) ^ (2 : ℕ) *
            (-negativeCurvatureInitialCurvature f (x k) (s k) (d k))) ≤
          2 * (f (x k) - f (x (k + 1))) := by
      nlinarith [hdrop]
    have hdiv :
        (α k) ^ (2 : ℕ) *
            (-negativeCurvatureInitialCurvature f (x k) (s k) (d k)) ≤
          (2 * (f (x k) - f (x (k + 1)))) / ρ := by
      exact (le_div_iff₀ hρ_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hρu)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have hUpper :
      Tendsto (fun k ↦ (2 / ρ) * (f (x k) - f (x (k + 1)))) atTop (𝓝 0) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hGap.const_mul (2 / ρ)
  -- Squeeze the nonnegative scaled curvature term beneath the vanishing objective gap majorant.
  exact squeeze_zero hScaled_nonneg hScaled_le hUpper

/-- Helper for Chapter03 Theorem 3.5.10: along any subsequence on which the initial-curvature
coefficient stays uniformly negative, the accepted step sizes cannot converge to `0`. -/
private lemma stepSizeSubseq_not_tendsto_zero_of_initialCurvature_floor
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ}
    {ρ σ : ℝ} {φ : ℕ → ℕ} {η : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ)
    (hη_pos : 0 < η)
    (hfloor :
      ∀ n,
        η ≤ -negativeCurvatureInitialCurvature f (x (φ n)) (s (φ n)) (d (φ n))) :
    ¬ Tendsto (fun n ↦ α (φ n)) atTop (𝓝 0) := by
  intro hAlpha
  let ε₀ : ℝ := ((1 - σ) * η) / 2
  have hOneSubSigma_pos : 0 < 1 - σ := sub_pos.mpr hSeq.sigma_mem_Ioo.2
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  obtain ⟨δ, hδ_pos, hLinear⟩ :=
    negativeCurvaturePathSlope_uniformLinearization
      hD hC2 hLevelCompact hSeq ε₀ hε₀_pos
  have hEventuallySmall : ∀ᶠ n in atTop, α (φ n) < δ := by
    rw [Metric.tendsto_nhds] at hAlpha
    refine (hAlpha δ hδ_pos).mono ?_
    intro n hn
    have hdist : |α (φ n)| < δ := by
      simpa [Real.dist_eq] using hn
    exact by simpa [abs_of_nonneg (hSeq.step_size_pos (φ n)).le] using hdist
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEventuallySmall
  have hright_nonpos :
      inner ℝ (d (φ N)) (gradient f (x (φ N))) ≤ 0 := by
    rcases hSeq.descent_pair (φ N) with hpair | hpair
    · exact hpair.inner_right_nonpos
    · exact hpair.inner_right_nonpos
  have hα_pos : 0 < α (φ N) := hSeq.step_size_pos (φ N)
  have hα_le : α (φ N) ≤ δ := (hN N le_rfl).le
  have hLinearN :=
    hLinear (φ N) hα_pos hα_le
  have hCurvatureN := hSeq.curvature_condition (φ N)
  have hDefectLower :
      (1 - σ) * η * α (φ N) ≤
        negativeCurvaturePathSlope f (x (φ N)) (s (φ N)) (d (φ N)) (α (φ N)) -
          negativeCurvaturePathSlope f (x (φ N)) (s (φ N)) (d (φ N)) 0 -
          α (φ N) * negativeCurvatureInitialCurvature f (x (φ N)) (s (φ N)) (d (φ N)) := by
    let p₀ := inner ℝ (d (φ N)) (gradient f (x (φ N)))
    let ic := negativeCurvatureInitialCurvature f (x (φ N)) (s (φ N)) (d (φ N))
    let defect :=
      negativeCurvaturePathSlope f (x (φ N)) (s (φ N)) (d (φ N)) (α (φ N)) -
        negativeCurvaturePathSlope f (x (φ N)) (s (φ N)) (d (φ N)) 0 -
        α (φ N) * ic
    have hPathSlope_zero :
        negativeCurvaturePathSlope f (x (φ N)) (s (φ N)) (d (φ N)) 0 = p₀ := by
      dsimp [negativeCurvaturePathSlope, p₀, negativeCurvatureSearchPath]
      simp
    have hic_le : ic ≤ -η := by
      dsimp [ic]
      linarith [hfloor N]
    have hsum_le :
        p₀ + α (φ N) * ic ≤ -η * α (φ N) := by
      have haic_le : α (φ N) * ic ≤ α (φ N) * (-η) :=
        mul_le_mul_of_nonneg_left hic_le hα_pos.le
      dsimp [p₀]
      linarith
    have hCurvRearr :
        -(1 - σ) * (p₀ + α (φ N) * ic) ≤ defect := by
      dsimp [defect, p₀, ic]
      rw [hPathSlope_zero]
      linarith [hCurvatureN]
    have hFloorPart :
        (1 - σ) * η * α (φ N) ≤ -(1 - σ) * (p₀ + α (φ N) * ic) := by
      nlinarith [hsum_le, hOneSubSigma_pos]
    exact le_trans hFloorPart hCurvRearr
  have hContrad :
      (1 - σ) * η * α (φ N) ≤ ε₀ * α (φ N) := by
    exact le_trans hDefectLower (le_trans (le_abs_self _) hLinearN)
  dsimp [ε₀] at hContrad
  have hleft_pos : 0 < (1 - σ) * η * α (φ N) := by positivity
  nlinarith

/-- Helper for Chapter03 Theorem 3.5.10: the combined second-order coefficient
`negativeCurvatureInitialCurvature f (x k) (s k) (d k)` converges to `0`. -/
private lemma negativeCurvatureInitialCurvature_tendsto_zero
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ) :
    Tendsto
      (fun k ↦ negativeCurvatureInitialCurvature f (x k) (s k) (d k))
      atTop (𝓝 0) := by
  by_contra hNot
  have hNotMetric :
      ¬ Tendsto
        (fun k ↦ negativeCurvatureInitialCurvature f (x k) (s k) (d k))
        atTop (𝓝 (0 : ℝ)) := hNot
  rw [Metric.tendsto_nhds] at hNotMetric
  push Not at hNotMetric
  rcases hNotMetric with ⟨η, hη_pos, hfreq⟩
  have hfreq_ge :
      ∃ᶠ k : ℕ in atTop,
        η ≤ -negativeCurvatureInitialCurvature f (x k) (s k) (d k) := by
    refine hfreq.mono ?_
    intro k hk
    have hk' :
        η ≤ |negativeCurvatureInitialCurvature f (x k) (s k) (d k)| := by
      simpa [Real.dist_eq] using hk
    have hnonpos :
        negativeCurvatureInitialCurvature f (x k) (s k) (d k) ≤ 0 :=
      negativeCurvatureInitialCurvature_nonpos hSeq.toSecondOrderWolfeRun k
    simpa [abs_of_nonpos hnonpos] using hk'
  obtain ⟨φ, hφmono, hφfreq⟩ := extraction_of_frequently_atTop hfreq_ge
  have hScaledSubseq :
      Tendsto
        (fun n ↦ (α (φ n)) ^ (2 : ℕ) *
          (-negativeCurvatureInitialCurvature f (x (φ n)) (s (φ n)) (d (φ n))))
        atTop (𝓝 0) := by
    exact (scaledInitialCurvature_tendsto_zero hC2 hLevelCompact hSeq).comp hφmono.tendsto_atTop
  have hAlphaSubseq :
      Tendsto (fun n ↦ α (φ n)) atTop (𝓝 0) := by
    -- The scaled quantity can vanish under a fixed curvature floor only if the step sizes vanish.
    refine tendstoZeroOfMulSqLeOfTendstoZero hη_pos ?_ hScaledSubseq
    intro n
    have hpow_nonneg : 0 ≤ (α (φ n)) ^ (2 : ℕ) := by positivity
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left (hφfreq n) hpow_nonneg
  exact
    (stepSizeSubseq_not_tendsto_zero_of_initialCurvature_floor
      hD hC2 hLevelCompact hSeq hη_pos (fun n ↦ hφfreq n)) hAlphaSubseq

/-- Helper for Chapter03 Theorem 3.5.10: the negative first-order pairing is controlled by the
combined initial-curvature coefficient. -/
private lemma negativeCurvatureNegGradientPairing_bounds
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ)
    (k : ℕ) :
    0 ≤ -inner ℝ (s k) (gradient f (x k)) ∧
      -inner ℝ (s k) (gradient f (x k)) ≤
        (-negativeCurvatureInitialCurvature f (x k) (s k) (d k)) / 2 := by
  -- The nonpositive Hessian term only enlarges the negated combined coefficient.
  have hleft :
      inner ℝ (s k) (gradient f (x k)) ≤ 0 :=
    IsDescentPairAt.inner_left_nonpos (hSeq.descent_pair k)
  have hcurv :
      hessianQuadraticAt f (x k) (d k) ≤ 0 :=
    IsDescentPairAt.hessianQuadratic_nonpos (hSeq.descent_pair k)
  constructor
  · linarith
  · dsimp [negativeCurvatureInitialCurvature]
    linarith

/-- Helper for Chapter03 Theorem 3.5.10: the negative Hessian quadratic term is controlled by the
same initial-curvature coefficient. -/
private lemma negativeCurvatureNegCurvature_bounds
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ} {ρ σ : ℝ}
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ)
    (k : ℕ) :
    0 ≤ -hessianQuadraticAt f (x k) (d k) ∧
      -hessianQuadraticAt f (x k) (d k) ≤
        -negativeCurvatureInitialCurvature f (x k) (s k) (d k) := by
  -- Dropping the nonpositive first-order term can only decrease the negated coefficient.
  have hleft :
      inner ℝ (s k) (gradient f (x k)) ≤ 0 :=
    IsDescentPairAt.inner_left_nonpos (hSeq.descent_pair k)
  have hcurv :
      hessianQuadraticAt f (x k) (d k) ≤ 0 :=
    IsDescentPairAt.hessianQuadratic_nonpos (hSeq.descent_pair k)
  constructor
  · linarith
  · dsimp [negativeCurvatureInitialCurvature]
    linarith

/-- sun_yuan_otm_ch03_theorem_3_5_10_0179 / Chapter03 Theorem 3.5.10 (1): if the negative
curvature direction iterates stay in the compact level set `L(x₀)` and satisfy the
source-faithful second-order step rule `(3.5.50)`-`(3.5.52)` encoded by
`BoundedWolfePairSequence`, then `g_kᵀ s_k ⟶ 0`. -/
theorem BoundedWolfePairSequence.firstOrderPairing_tendsto_zero
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ}
    {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ) :
    Tendsto (fun k ↦ inner ℝ (s k) (gradient f (x k))) atTop (𝓝 0) := by
  -- First prove the shared initial-curvature coefficient converges to `0`.
  have hInitial :
      Tendsto
        (fun k ↦ negativeCurvatureInitialCurvature f (x k) (s k) (d k))
        atTop (𝓝 0) :=
    negativeCurvatureInitialCurvature_tendsto_zero hD hC2 hLevelCompact hSeq
  have hUpper :
      Tendsto
        (fun k ↦
          (-negativeCurvatureInitialCurvature f (x k) (s k) (d k)) / 2)
        atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hInitial.neg.const_mul (1 / (2 : ℝ))
  have hNegPairing :
      Tendsto (fun k ↦ -inner ℝ (s k) (gradient f (x k))) atTop (𝓝 0) := by
    -- Squeeze the nonnegative sequence `-⟪s_k, ∇f(x_k)⟫` beneath the vanishing owner.
    refine squeeze_zero ?_ ?_ hUpper
    · intro k
      exact (negativeCurvatureNegGradientPairing_bounds hSeq k).1
    · intro k
      exact (negativeCurvatureNegGradientPairing_bounds hSeq k).2
  simpa using hNegPairing.neg

/-- Chapter03 Theorem 3.5.10 (2): under the same compact-level-set and source-faithful
second-order-step-rule hypotheses, `d_kᵀ G_k d_k ⟶ 0`, written canonically as
`hessianQuadraticAt f (x_k) d_k ⟶ 0`. -/
theorem BoundedWolfePairSequence.hessianQuadratic_tendsto_zero
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ}
    {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : BoundedWolfePairSequence f D x₀ x s d α ρ σ) :
    Tendsto (fun k ↦ hessianQuadraticAt f (x k) (d k)) atTop (𝓝 0) := by
  -- Reuse the same vanishing owner and squeeze the curvature term against it.
  have hInitial :
      Tendsto
        (fun k ↦ negativeCurvatureInitialCurvature f (x k) (s k) (d k))
        atTop (𝓝 0) :=
    negativeCurvatureInitialCurvature_tendsto_zero hD hC2 hLevelCompact hSeq
  have hUpper :
      Tendsto
        (fun k ↦ -negativeCurvatureInitialCurvature f (x k) (s k) (d k))
        atTop (𝓝 0) := by
    simpa using hInitial.neg
  have hNegCurvature :
      Tendsto (fun k ↦ -hessianQuadraticAt f (x k) (d k)) atTop (𝓝 0) := by
    refine squeeze_zero ?_ ?_ hUpper
    · intro k
      exact (negativeCurvatureNegCurvature_bounds hSeq k).1
    · intro k
      exact (negativeCurvatureNegCurvature_bounds hSeq k).2
  simpa using hNegCurvature.neg

/-- The first-order conclusion of 3.5.10 for the negative-gradient choice. -/
theorem negativeCurvatureDirection_firstOrderPairing_tendsto_zero
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ}
    {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    Tendsto (fun k ↦ inner ℝ (s k) (gradient f (x k))) atTop (𝓝 0) :=
  (boundedWolfe_of_gradient hD hC2 hLevelCompact hSeq).firstOrderPairing_tendsto_zero hD hC2 hLevelCompact

/-- The curvature conclusion of 3.5.10 for the negative-gradient choice. -/
theorem negativeCurvatureDirection_hessianQuadratic_tendsto_zero
    {D : Set E} {f : E → ℝ} {x₀ : E} {x s d : ℕ → E} {α : ℕ → ℝ}
    {ρ σ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsBoundedNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ) :
    Tendsto (fun k ↦ hessianQuadraticAt f (x k) (d k)) atTop (𝓝 0) :=
  (boundedWolfe_of_gradient hD hC2 hLevelCompact hSeq).hessianQuadratic_tendsto_zero hD hC2 hLevelCompact

end NegativeCurvatureDirectionMethod
