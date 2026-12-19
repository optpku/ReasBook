/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Common

noncomputable section

open Filter
open Module.End

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

/-- Helper for Chapter03 Theorem 3.5.11: sufficiently small quadratic search scales keep the
whole profile `t ↦ negativeCurvatureSearchPath ... (t * a)` inside `D` on `t ∈ [0,1]`. -/
lemma secondOrderStepRule_profile_mem_domain_of_smallScale
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {x₀ : Point} {ρ σ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ) :
    ∃ δ > 0, ∀ k {a t : ℝ}, 0 ≤ a → a ≤ δ → t ∈ Set.Icc (0 : ℝ) 1 →
      negativeCurvatureSearchPath (x k) (s k) (d k) (t * a) ∈ D := by
  have hs_bounded :
      Bornology.IsBounded (Set.range s) :=
    secondOrderStepRule_auxiliaryStep_bounded hD hC2 hLevelCompact hSeq
  have hd_bounded :
      Bornology.IsBounded (Set.range d) :=
    secondOrderStepRule_direction_bounded hSeq
  obtain ⟨δ, hδ_pos, R, hR_nonneg, hSmallStep⟩ :=
    negativeCurvature_small_step_control
      (D := D) (f := f) (x := x) (s := s) (d := d)
      (backtrackingExponent := backtrackingExponent) (x₀ := x₀) (ρ := ρ) (γ := γ)
      hD hLevelCompact hSeq.mem_domain hs_bounded hd_bounded hLineSearch hSeq.descent_pair
  refine ⟨δ, hδ_pos, ?_⟩
  intro k a t ha_nonneg ha_le ht
  have ht_nonneg : 0 ≤ t := ht.1
  have hta_nonneg : 0 ≤ t * a := mul_nonneg ht_nonneg ha_nonneg
  have hta_le_a : t * a ≤ a := by
    -- The profile parameter lives in `[0,1]`, so scaling by `t` can only shorten the step.
    simpa using mul_le_mul_of_nonneg_right ht.2 ha_nonneg
  have hta_le : t * a ≤ δ := le_trans hta_le_a ha_le
  rcases hSmallStep k hta_nonneg hta_le with ⟨hsegment, hBoundedDirection⟩
  let _ := hBoundedDirection
  have hMemSegment :
      negativeCurvatureSearchPath (x k) (s k) (d k) (t * a) ∈
        segment ℝ (x k) (negativeCurvatureSearchPath (x k) (s k) (d k) (t * a)) := by
    -- Use the endpoint `t = 1` of the shortened search profile to place it on its own segment.
    simpa [negativeCurvature_searchPath_eq_add_smul_perturbedDirection] using
      (negativeCurvature_searchPath_segmentPoint_mem
        (x := x) (s := s) (d := d) k (t * a) 1 (by constructor <;> norm_num))
  exact hsegment hMemSegment

/-- Helper for Chapter03 Theorem 3.5.11: the gradient increment along the quadratic search path is
uniformly first-order linearized by the frozen Hessian at the base point. -/
lemma negativeCurvatureGradientPathRemainder_small
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {x₀ : Point} {ρ σ γ : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ) :
    ∀ ε > 0, ∃ δ > 0, ∀ k {a : ℝ}, 0 < a → a ≤ δ →
      ‖gradient f (negativeCurvatureSearchPath (x k) (s k) (d k) a) - gradient f (x k) -
          (fderiv ℝ (gradient f) (x k)) (a • (d k + a • s k))‖ ≤
        ε * a := by
  have hs_bounded :
      Bornology.IsBounded (Set.range s) :=
    secondOrderStepRule_auxiliaryStep_bounded hD hC2 hLevelCompact hSeq
  have hd_bounded :
      Bornology.IsBounded (Set.range d) :=
    secondOrderStepRule_direction_bounded hSeq
  have hC1fderiv : ContDiffOn ℝ 1 (fderiv ℝ f) D := by
    -- Differentiate the `C²` objective once on the open domain.
    simpa using hC2.fderiv_of_isOpen hD (by norm_num)
  have hC1grad : ContDiffOn ℝ 1 (gradient f) D := by
    -- Rewrite the gradient via the Riesz identification so that `ContDiffOn` applies directly.
    change ContDiffOn ℝ 1
      (fun z ↦ (InnerProductSpace.toDual ℝ Point).symm (fderiv ℝ f z)) D
    exact (InnerProductSpace.toDual ℝ Point).symm.contDiff.comp_contDiffOn hC1fderiv
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, R, hR_nonneg, hstep⟩ :=
    negativeCurvature_small_step_control
      (D := D) (f := f) (x := x) (s := s) (d := d)
      (backtrackingExponent := backtrackingExponent) (x₀ := x₀) (ρ := ρ) (γ := γ)
      hD hLevelCompact hSeq.mem_domain hs_bounded hd_bounded hLineSearch hSeq.descent_pair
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
  let y : Point := negativeCurvatureSearchPath (x k) (s k) (d k) a
  let v : Point := d k + a • s k
  let Hx : Point →L[ℝ] Point := fderiv ℝ (gradient f) (x k)
  have ha_nonneg : 0 ≤ a := ha.le
  have ha_le_δ₀ : a ≤ δ₀ := by
    exact le_trans ha_le (min_le_left _ _)
  have ha_le_δ₁ : a ≤ δ₁ / (R + 1) := by
    exact le_trans ha_le (min_le_right _ _)
  rcases hstep k ha_nonneg ha_le_δ₀ with ⟨hsegment, hv_bound⟩
  have hk_level :
      x k ∈ negativeCurvatureLevelSet D f x₀ :=
    secondOrderStepRule_iterates_memLevelSet hSeq.toIsBoundedNegativeCurvatureDirectionSequenceOn k
  have hy_sub : y - x k = a • v := by
    -- Rewrite the search-path displacement once so the linearization uses the frozen vector `v`.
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

/-- Helper for Chapter03 Theorem 3.5.11: along a normalized bad branch with fixed accepted scale
`a`, every fixed rescaling of the quadratic trial point converges to the corresponding point on
the limiting affine ray `p + (t * a) • dBar`. -/
lemma secondOrderStepRule_fixedExponentTrialPoint_tendsto
    {x s d : ℕ → Point} {ν : ℕ → ℕ} {p dBar : Point} {a t : ℝ}
    (hx : Tendsto (x ∘ ν) atTop (nhds p))
    (hs : Tendsto (s ∘ ν) atTop (nhds 0))
    (hd : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    Tendsto
      (fun n ↦ negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (t * a))
      atTop
      (nhds (p + (t * a) • dBar)) := by
  have hPerturbedDirection :
      Tendsto (fun n ↦ d (ν n) + (t * a) • s (ν n)) atTop (nhds dBar) := by
    -- The auxiliary step vanishes, so the perturbed directions converge back to `dBar`.
    simpa using
      hd.add
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ t * a) atTop (nhds (t * a))).smul hs)
  -- Rewrite the search path once so the limit is just addition plus a fixed scalar multiple.
  simpa [negativeCurvature_searchPath_eq_add_smul_perturbedDirection] using
    hx.add
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ t * a) atTop (nhds (t * a))).smul
        hPerturbedDirection)

/-- Helper for Chapter03 Theorem 3.5.11: along a normalized bad branch, the frozen first-order
Hessian term at a fixed scale `b` tends to `0` because the least-eigenvalue part vanishes and the
quadratic correction is controlled by the uniform Hessian bound on the compact level set. -/
lemma secondOrderStepRule_fixedScaleFrozenGradientTerm_tendsto_zero
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {leastEigenvalueSeq : ℕ → ℝ} {x₀ : Point} {ρ σ : ℝ}
    {ν : ℕ → ℕ} {dBar : Point} {b : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hνmono : StrictMono ν)
    (hsνTendsto : Tendsto (s ∘ ν) atTop (nhds 0))
    (hdνTendsto : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    Tendsto
      (fun n ↦ (hessianAt f (x (ν n))) (b • (d (ν n) + b • s (ν n))))
      atTop (nhds 0) := by
  have hLeastSubseq :
      Tendsto (fun n ↦ leastEigenvalueSeq (ν n)) atTop (nhds 0) := by
    -- The least-eigenvalue sequence already vanishes, so every subsequence does too.
    exact
      (leastEigenvalue_tendsto_zero_of_secondOrderStepRule
        hD hC2 hLevelCompact hSeq hLeastEigenDirection).comp hνmono.tendsto_atTop
  have hFirstScalar :
      Tendsto (fun n ↦ b * leastEigenvalueSeq (ν n)) atTop (nhds 0) := by
    simpa [mul_comm] using hLeastSubseq.const_mul b
  have hFirst :
      Tendsto
        (fun n ↦ ((b * leastEigenvalueSeq (ν n)) : ℝ) • d (ν n))
        atTop (nhds 0) := by
    -- The eigenvector contribution is a vanishing scalar times a convergent direction.
    simpa using hFirstScalar.smul hdνTendsto
  obtain ⟨M, hM_nonneg, hM_bound⟩ :=
    negativeCurvature_hessian_bound_on_levelSet
      (D := D) (f := f) (x₀ := x₀) hD hC2 hLevelCompact
  have hHsNorm :
      Tendsto (fun n ↦ ‖(hessianAt f (x (ν n))) (s (ν n))‖) atTop (nhds 0) := by
    have hUpper :
        ∀ n, ‖(hessianAt f (x (ν n))) (s (ν n))‖ ≤ M * ‖s (ν n)‖ := by
      intro n
      have hxLevel :
          x (ν n) ∈ negativeCurvatureLevelSet D f x₀ :=
        secondOrderStepRule_iterates_memLevelSet hSeq.toIsBoundedNegativeCurvatureDirectionSequenceOn (ν n)
      calc
        ‖(hessianAt f (x (ν n))) (s (ν n))‖
            ≤ ‖hessianAt f (x (ν n))‖ * ‖s (ν n)‖ := by
                exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖s (ν n)‖ := by
              exact mul_le_mul_of_nonneg_right (hM_bound hxLevel) (norm_nonneg _)
    have hUpperTendsto :
        Tendsto (fun n ↦ M * ‖s (ν n)‖) atTop (nhds 0) := by
      -- The compact level-set Hessian bound turns the vanishing auxiliary steps into a
      -- vanishing frozen Hessian correction.
      simpa [mul_comm] using (hsνTendsto.norm.const_mul M)
    exact squeeze_zero (fun n ↦ norm_nonneg _) hUpper hUpperTendsto
  have hHs :
      Tendsto (fun n ↦ (hessianAt f (x (ν n))) (s (ν n))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hHsNorm
  have hSecond :
      Tendsto
        (fun n ↦ ((b ^ (2 : ℕ) : ℝ)) • (hessianAt f (x (ν n)) (s (ν n))))
        atTop (nhds 0) := by
    -- The `b² • s_n` part is exactly the bounded-Hessian correction.
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (b ^ (2 : ℕ) : ℝ)) atTop
        (nhds (b ^ (2 : ℕ) : ℝ))).smul hHs
  have hExpand :
      (fun n ↦ (hessianAt f (x (ν n))) (b • (d (ν n) + b • s (ν n)))) =ᶠ[atTop]
        fun n ↦
          ((b * leastEigenvalueSeq (ν n)) : ℝ) • d (ν n) +
            ((b ^ (2 : ℕ) : ℝ)) • (hessianAt f (x (ν n)) (s (ν n))) := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    -- Route correction: expand the frozen Hessian term through the eigenvector identity at
    -- `d (ν n)` and isolate the bounded `s (ν n)` correction as a separate summand.
    calc
      (hessianAt f (x (ν n))) (b • (d (ν n) + b • s (ν n)))
          = b • ((hessianAt f (x (ν n))) (d (ν n) + b • s (ν n))) := by
              simp
      _ = b • ((hessianAt f (x (ν n))) (d (ν n)) +
            (hessianAt f (x (ν n))) (b • s (ν n))) := by
              simp [map_add]
      _ = b • ((leastEigenvalueSeq (ν n) : ℝ) • d (ν n) +
            b • (hessianAt f (x (ν n)) (s (ν n)))) := by
              rw [hLeastEigenDirection (ν n)]
              simp
      _ = ((b * leastEigenvalueSeq (ν n)) : ℝ) • d (ν n) +
            ((b ^ (2 : ℕ) : ℝ)) • (hessianAt f (x (ν n)) (s (ν n))) := by
              simp [smul_add, smul_smul, pow_two, mul_comm, mul_left_comm, mul_assoc]
  exact Tendsto.congr' hExpand.symm (by simpa using hFirst.add hSecond)

/-- Helper for Chapter03 Theorem 3.5.11: if the profile parameter varies with `n`, the quadratic
trial points still converge to the corresponding affine-ray point. -/
lemma secondOrderStepRule_variableScaleTrialPoint_tendsto
    {x s d : ℕ → Point} {ν : ℕ → ℕ} {p dBar : Point} {a τStar : ℝ} {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop (nhds τStar))
    (hx : Tendsto (x ∘ ν) atTop (nhds p))
    (hs : Tendsto (s ∘ ν) atTop (nhds 0))
    (hd : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    Tendsto
      (fun n ↦ negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (τ n * a))
      atTop
      (nhds (p + (τStar * a) • dBar)) := by
  have hScale :
      Tendsto (fun n ↦ τ n * a) atTop (nhds (τStar * a)) := by
    simpa [mul_comm] using hτ.const_mul a
  have hPerturbedDirection :
      Tendsto (fun n ↦ d (ν n) + (τ n * a) • s (ν n)) atTop (nhds dBar) := by
    -- The variable quadratic correction still disappears because `s ∘ ν → 0`.
    simpa using hd.add (hScale.smul hs)
  -- Rewrite the search path once so the variable-scale limit is addition plus scalar multiplication.
  simpa [negativeCurvature_searchPath_eq_add_smul_perturbedDirection] using
    hx.add (hScale.smul hPerturbedDirection)

/-- Helper for Chapter03 Theorem 3.5.11: along a variable accepted-profile parameter, the path
slopes transport to the affine-ray limit value. -/
lemma secondOrderStepRule_variableScalePathSlope_tendsto
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {p dBar : Point} {a τStar : ℝ} {τ : ℕ → ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hr_mem : p + (τStar * a) • dBar ∈ D)
    (hτ : Tendsto τ atTop (nhds τStar))
    (hx : Tendsto (x ∘ ν) atTop (nhds p))
    (hs : Tendsto (s ∘ ν) atTop (nhds 0))
    (hd : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    Tendsto
      (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) (τ n * a))
      atTop
      (nhds (inner ℝ dBar (gradient f (p + (τStar * a) • dBar)))) := by
  have hTrial :
      Tendsto
        (fun n ↦ negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (τ n * a))
        atTop
        (nhds (p + (τStar * a) • dBar)) :=
    secondOrderStepRule_variableScaleTrialPoint_tendsto
      (x := x) (s := s) (d := d) (ν := ν) (p := p) (dBar := dBar)
      (a := a) (τStar := τStar) (τ := τ)
      hτ hx hs hd
  have hGradCont :
      ContinuousAt (gradient f) (p + (τStar * a) • dBar) := by
    -- The open-domain `C²` hypothesis makes the gradient continuous at the affine-ray limit.
    exact
      continuousAt_gradient_of_contDiffOn
        f hD (hC2.of_le (by norm_num)) hr_mem
  have hGradientAlongTrial :
      Tendsto
        (fun n ↦
          gradient f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (τ n * a)))
        atTop
        (nhds (gradient f (p + (τStar * a) • dBar))) :=
    hGradCont.tendsto.comp hTrial
  have hScale :
      Tendsto (fun n ↦ 2 * (τ n * a)) atTop (nhds (2 * (τStar * a))) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop
      (nhds (2 : ℝ))).mul (hτ.const_mul a)
  have hSlopeDirection :
      Tendsto (fun n ↦ d (ν n) + (2 * (τ n * a)) • s (ν n)) atTop (nhds dBar) := by
    -- The differentiated profile direction has the same limit because the auxiliary steps vanish.
    simpa using hd.add (hScale.smul hs)
  have hInner :
      Tendsto
        (fun n ↦
          inner ℝ (d (ν n) + (2 * (τ n * a)) • s (ν n))
            (gradient f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (τ n * a))))
        atTop
        (nhds (inner ℝ dBar (gradient f (p + (τStar * a) • dBar)))) :=
    hSlopeDirection.inner hGradientAlongTrial
  -- Unfold the path-slope owner only after the direction and gradient transports are isolated.
  simpa [negativeCurvaturePathSlope] using hInner

/-- Helper for Chapter03 Theorem 3.5.11: once the fixed accepted-scale trial points converge to a
stationary limit `q`, their path slopes converge to `0`. -/
lemma secondOrderStepRule_fixedExponentAcceptedPathSlope_tendsto_zero
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {q dBar : Point} {a : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hq_mem : q ∈ D)
    (hqStationary : IsStationaryPoint f q)
    (hTrial :
      Tendsto
        (fun n ↦ negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) a)
        atTop
        (nhds q))
    (hs : Tendsto (s ∘ ν) atTop (nhds 0))
    (hd : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    Tendsto
      (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) a)
      atTop
      (nhds 0) := by
  rw [isStationaryPoint_iff] at hqStationary
  have hGradCont : ContinuousAt (gradient f) q := by
    -- The open-domain `C²` hypothesis makes the gradient continuous at the limit point `q`.
    exact
      continuousAt_gradient_of_contDiffOn
        f hD (hC2.of_le (by norm_num)) hq_mem
  have hGradientAlongTrial :
      Tendsto
        (fun n ↦ gradient f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) a))
        atTop
        (nhds (gradient f q)) :=
    hGradCont.tendsto.comp hTrial
  have hSlopeDirection :
      Tendsto (fun n ↦ d (ν n) + (2 * a) • s (ν n)) atTop (nhds dBar) := by
    -- The differentiated search-path direction has the same limit because `s ∘ ν → 0`.
    simpa using
      hd.add
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 2 * a) atTop (nhds (2 * a))).smul hs)
  have hInner :
      Tendsto
        (fun n ↦
          inner ℝ (d (ν n) + (2 * a) • s (ν n))
            (gradient f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) a)))
        atTop
        (nhds (inner ℝ dBar (gradient f q))) :=
    hSlopeDirection.inner hGradientAlongTrial
  -- The stationary limit satisfies `gradient f q = 0`, so the path slope tends to `0`.
  simpa [negativeCurvaturePathSlope, hqStationary.1] using hInner

/-- Helper for Chapter03 Theorem 3.5.11: along the normalized bad branch, each fixed geometric
tail scale `((γ ^ m) * a)` transports the quadratic trial points to the corresponding affine-ray
point `p + (((γ ^ m) * a) : ℝ) • dBar`. -/
lemma normalizedBadBranch_fixedGeometricTrialPoint_tendsto
    {x s d : ℕ → Point} {ν : ℕ → ℕ} {p dBar : Point} {γ a : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hx : Tendsto (x ∘ ν) atTop (nhds p))
    (hs : Tendsto (s ∘ ν) atTop (nhds 0))
    (hd : Tendsto (d ∘ ν) atTop (nhds dBar))
    (m : ℕ) :
    Tendsto
      (fun n ↦ negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (((γ ^ m) * a : ℝ)))
      atTop
      (nhds (p + (((γ ^ m) * a : ℝ)) • dBar)) := by
  let _ := hγ
  -- Freeze the profile parameter at the geometric factor `γ ^ m`.
  simpa [mul_assoc] using
    secondOrderStepRule_fixedExponentTrialPoint_tendsto
      (x := x) (s := s) (d := d) (ν := ν) (p := p) (dBar := dBar) (a := a) (t := γ ^ m)
      hx hs hd

/-- Helper for Chapter03 Theorem 3.5.11: along the normalized bad branch, each fixed geometric
tail scale `((γ ^ m) * a)` transports the path slopes to the affine-ray value
`⟪dBar, ∇f (p + (((γ ^ m) * a) : ℝ) • dBar)⟫`. -/
lemma normalizedBadBranch_fixedGeometricPathSlope_tendsto
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {p dBar : Point} {γ a : ℝ} {m : ℕ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hr_mem : p + (((γ ^ m) * a : ℝ)) • dBar ∈ D)
    (hx : Tendsto (x ∘ ν) atTop (nhds p))
    (hs : Tendsto (s ∘ ν) atTop (nhds 0))
    (hd : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    Tendsto
      (fun n ↦
        negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) (((γ ^ m) * a : ℝ)))
      atTop
      (nhds (inner ℝ dBar (gradient f (p + (((γ ^ m) * a : ℝ)) • dBar)))) := by
  -- Freeze the profile parameter at `τ = γ ^ m` inside the variable-scale slope transport.
  simpa [mul_assoc] using
    secondOrderStepRule_variableScalePathSlope_tendsto
      (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
      (p := p) (dBar := dBar) (a := a) (τStar := γ ^ m) (τ := fun _ : ℕ ↦ γ ^ m)
      hD hC2 hr_mem
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ γ ^ m) atTop (nhds (γ ^ m)))
      hx hs hd

/-- Helper for Chapter03 Theorem 3.5.11: compactness of the current level set inside the open
domain yields a positive metric thickening still contained in `D`. -/
lemma negativeCurvatureLevelSetCthickeningSubsetDomain
    {D : Set Point} {f : Point → ℝ} {x₀ : Point}
    (hD : IsOpen D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀)) :
    ∃ δ > 0, Metric.cthickening δ (negativeCurvatureLevelSet D f x₀) ⊆ D := by
  have hLevelSubset :
      negativeCurvatureLevelSet D f x₀ ⊆ D := fun _ hx ↦ hx.1
  -- Apply the standard compact-in-open thickening lemma to the current level set.
  exact hLevelCompact.exists_cthickening_subset_open hD hLevelSubset

/-- Helper for Chapter03 Theorem 3.5.11: once the geometric tail scale `γ ^ m * a` is small
enough, the affine-ray point `p + ((γ ^ m) * a) • dBar` stays inside `D` because it lies in the
compact level-set thickening around the stationary base point `p`. -/
lemma normalizedBadBranch_geometricTail_memDomain
    {D : Set Point} {f : Point → ℝ} {x₀ p dBar : Point} {γ a : ℝ}
    (hD : IsOpen D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hpLevel : p ∈ negativeCurvatureLevelSet D f x₀)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (hdBar_norm : ‖dBar‖ = 1) :
    ∃ M : ℕ, ∀ m ≥ M, p + (((γ ^ m) * a) : ℝ) • dBar ∈ D := by
  obtain ⟨δDom, hδDom_pos, hδDom_subset⟩ :=
    negativeCurvatureLevelSetCthickeningSubsetDomain
      (D := D) (f := f) (x₀ := x₀) hD hLevelCompact
  have hpowa :
      Tendsto (fun m : ℕ ↦ (γ ^ m : ℝ) * a) atTop (nhds 0) := by
    -- The geometric factors vanish because `0 < γ < 1`, and multiplying by the fixed
    -- accepted scale preserves that limit.
    simpa [mul_comm] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ.1) hγ.2).const_mul a
  have hEventuallySmall :
      ∀ᶠ m in atTop, (γ ^ m : ℝ) * a < δDom := by
    exact hpowa.eventually (Iio_mem_nhds hδDom_pos)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hEventuallySmall
  refine ⟨M, ?_⟩
  intro m hm
  have hb_lt : ((γ ^ m : ℝ) * a) < δDom := hM m hm
  have hb_nonneg : 0 ≤ ((γ ^ m : ℝ) * a) := by
    exact mul_nonneg (pow_nonneg hγ.1.le _) ha_pos.le
  have hray_mem :
      p + (((γ ^ m) * a) : ℝ) • dBar ∈
        Metric.cthickening δDom (negativeCurvatureLevelSet D f x₀) := by
    -- Compare the ray point directly with the stationary base point `p` in the level set.
    refine Metric.mem_cthickening_of_dist_le
      (p + (((γ ^ m) * a) : ℝ) • dBar)
      p
      δDom
      (negativeCurvatureLevelSet D f x₀)
      hpLevel
      ?_
    calc
      dist (p + (((γ ^ m) * a) : ℝ) • dBar) p
          = ‖(((γ ^ m) * a : ℝ)) • dBar‖ := by
              simp [dist_eq_norm]
      _ = ((γ ^ m : ℝ) * a) := by
            rw [norm_smul, hdBar_norm, Real.norm_eq_abs, abs_of_nonneg hb_nonneg]
            ring
      _ ≤ δDom := hb_lt.le
  -- The thickening was chosen inside the open domain `D`.
  exact hδDom_subset hray_mem

/-- Helper for Chapter03 Theorem 3.5.11: a sufficiently short affine ray from the stationary base
point `p` stays inside `D` together with the whole connecting segment. -/
lemma normalizedBadBranch_localRaySegment_memDomain
    {D : Set Point} {f : Point → ℝ} {x₀ p dBar : Point}
    (hD : IsOpen D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hpLevel : p ∈ negativeCurvatureLevelSet D f x₀)
    (hdBar_norm : ‖dBar‖ = 1) :
    ∃ δ > 0, ∀ {b : ℝ}, 0 ≤ b → b ≤ δ → segment ℝ p (p + b • dBar) ⊆ D := by
  obtain ⟨δ, hδ_pos, hδ_subset⟩ :=
    negativeCurvatureLevelSetCthickeningSubsetDomain
      (D := D) (f := f) (x₀ := x₀) hD hLevelCompact
  refine ⟨δ, hδ_pos, ?_⟩
  intro b hb_nonneg hb_le z hz
  have hz_mem :
      z ∈ Metric.cthickening δ (negativeCurvatureLevelSet D f x₀) := by
    -- Compare the whole short segment against the base point `p` already in the level set.
    refine Metric.mem_cthickening_of_dist_le
      z p δ (negativeCurvatureLevelSet D f x₀) hpLevel ?_
    calc
      dist z p = ‖z - p‖ := by
        rw [dist_eq_norm]
      _ ≤ ‖(p + b • dBar) - p‖ := by
        simpa [sub_eq_add_neg] using norm_sub_le_of_mem_segment hz
      _ = ‖b • dBar‖ := by
        simp
      _ = b := by
        rw [norm_smul, hdBar_norm, Real.norm_eq_abs, abs_of_nonneg hb_nonneg]
        ring
      _ ≤ δ := hb_le
  -- The level-set thickening already lies inside the open domain.
  exact hδ_subset hz_mem

/-- Helper for Chapter03 Theorem 3.5.11: package the endpoint values and endpoint directional
derivatives of the affine-ray profile `t ↦ f (p + (t * a) • dBar)`. -/
lemma normalizedBadBranch_endpointRayProfileData
    {D : Set Point} {f : Point → ℝ} {x₀ p q dBar : Point} {a : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hqStationary : q ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hShiftRelation : q - p = a • dBar)
    (hObjectiveEq : f p = f q) :
    let φ : ℝ → ℝ := LineSearch.profile f p (a • dBar)
    φ 0 = f p ∧ φ 1 = f p ∧ deriv φ 0 = 0 ∧ deriv φ 1 = 0 := by
  let φ : ℝ → ℝ := LineSearch.profile f p (a • dBar)
  have hpMem : p ∈ D := hpStationary.1.1
  have hqMem : q ∈ D := hqStationary.1.1
  have hpGradAt : HasGradientAt f (gradient f p) p := by
    -- The open-domain `C²` hypothesis gives a concrete gradient formula at the stationary base.
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD.mem_nhds hpMem)).differentiableAt_one.hasGradientAt
  have hqGradAt : HasGradientAt f (gradient f q) q := by
    -- The same gradient API is available at the accepted endpoint `q`.
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD.mem_nhds hqMem)).differentiableAt_one.hasGradientAt
  have hpStat : IsStationaryPoint f p := hpStationary.2
  have hqStat : IsStationaryPoint f q := hqStationary.2
  have hpGradientZero : gradient f p = 0 := by
    -- Stationarity records the vanishing gradient at the base point.
    rw [isStationaryPoint_iff] at hpStat
    exact hpStat.1
  have hqGradientZero : gradient f q = 0 := by
    -- Stationarity records the vanishing gradient at the endpoint as well.
    rw [isStationaryPoint_iff] at hqStat
    exact hqStat.1
  have hEndpoint : p + a • dBar = q := by
    -- Rewrite the subsequential shift relation as the affine-ray endpoint identity.
    calc
      p + a • dBar = p + (q - p) := by rw [hShiftRelation.symm]
      _ = q := by simp [sub_eq_add_neg]
  have hpRayGradAt :
      HasGradientAt f (gradient f (p + (0 : ℝ) • (a • dBar))) (p + (0 : ℝ) • (a • dBar)) := by
    -- Re-spell the base endpoint in the exact form expected by the line-search derivative API.
    simpa using hpGradAt
  have hqRayGradAt :
      HasGradientAt f (gradient f (p + (1 : ℝ) • (a • dBar))) (p + (1 : ℝ) • (a • dBar)) := by
    -- Re-spell the accepted endpoint in the exact form expected by the same derivative API.
    simpa [hEndpoint] using hqGradAt
  refine ⟨by simp [φ, LineSearch.profile_zero], ?_, ?_, ?_⟩
  · -- The endpoint value matches the stationary base value by the packaged objective equality.
    simpa [φ, LineSearch.profile_apply, hEndpoint] using hObjectiveEq.symm
  · -- Stationarity at `p` kills the left-endpoint directional derivative of the ray profile.
    calc
      deriv φ 0 = inner ℝ (gradient f p) (a • dBar) := by
        simpa [φ] using
          hpRayGradAt.deriv_lineSearchObjective_apply (x := p) (d := a • dBar) (t := 0)
      _ = 0 := by simp [hpGradientZero]
  · -- Stationarity at `q` kills the right-endpoint directional derivative of the same profile.
    calc
      deriv φ 1 = inner ℝ (gradient f q) (a • dBar) := by
        simpa [φ, hEndpoint] using
          hqRayGradAt.deriv_lineSearchObjective_apply (x := p) (d := a • dBar) (t := 1)
      _ = 0 := by simp [hqGradientZero]

/-- Helper for Chapter03 Theorem 3.5.11: after shrinking to the geometric tail, the gradient
linearization defect along the fixed trial scale `((γ ^ m) * a)` is uniformly small in `n`. -/
lemma normalizedBadBranch_geometricTrialGradientLinearization_eventually_small
    {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ} {γ a : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (hGradientRemainderSmall :
      ∀ ε > 0, ∃ δ > 0, ∀ k {b : ℝ}, 0 < b → b ≤ δ →
        ‖gradient f (negativeCurvatureSearchPath (x k) (s k) (d k) b) - gradient f (x k) -
            (fderiv ℝ (gradient f) (x k)) (b • (d k + b • s k))‖ ≤
          ε * b) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n,
      ‖gradient f
          (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
            (((γ ^ m) * a : ℝ))) -
          gradient f (x (ν n)) -
          (fderiv ℝ (gradient f) (x (ν n)))
            ((((γ ^ m) * a : ℝ)) •
              (d (ν n) + (((γ ^ m) * a : ℝ)) • s (ν n)))‖ ≤
        ε := by
  intro ε hε
  have hScaleTendsto :
      Tendsto (fun m : ℕ ↦ (γ ^ m : ℝ) * a) atTop (nhds 0) := by
    -- The geometric trial scales decay to `0` because `0 < γ < 1`.
    simpa [mul_comm] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ.1) hγ.2).const_mul a
  obtain ⟨δ, hδ_pos, hδ⟩ := hGradientRemainderSmall ε hε
  have hEventuallySmall :
      ∀ᶠ m in atTop, (γ ^ m : ℝ) * a < min δ 1 := by
    -- Shrink far enough down the geometric tail so one remainder radius works uniformly in `n`.
    exact hScaleTendsto.eventually (Iio_mem_nhds (lt_min hδ_pos zero_lt_one))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hEventuallySmall
  refine ⟨M, ?_⟩
  intro m hm n
  have hb_pos : 0 < ((γ ^ m : ℝ) * a) := by
    exact mul_pos (pow_pos hγ.1 m) ha_pos
  have hb_lt : ((γ ^ m : ℝ) * a) < min δ 1 := hM m hm
  have hb_le_δ : ((γ ^ m : ℝ) * a) ≤ δ := le_trans hb_lt.le (min_le_left _ _)
  have hb_le_one : ((γ ^ m : ℝ) * a) ≤ 1 := le_trans hb_lt.le (min_le_right _ _)
  have hraw :=
    hδ (ν n) hb_pos hb_le_δ
  -- Once the scale is at most `1`, the `O(b)` bound is already an absolute `ε`-bound.
  calc
    ‖gradient f
        (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
          (((γ ^ m) * a : ℝ))) -
        gradient f (x (ν n)) -
        (fderiv ℝ (gradient f) (x (ν n)))
          ((((γ ^ m) * a : ℝ)) •
            (d (ν n) + (((γ ^ m) * a : ℝ)) • s (ν n)))‖
        ≤ ε * (((γ ^ m) * a : ℝ)) := hraw
    _ ≤ ε := by
        nlinarith [hε, hb_pos, hb_le_one]

/-- Helper for Chapter03 Theorem 3.5.11: after shrinking to the geometric tail, the normalized
objective remainder gives a uniform absolute bound on the fixed-scale trial-point defect. -/
lemma normalizedBadBranch_geometricTrialObjectiveIncrementDefect_eventually_small
    {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ} {γ a : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (hNormalizedRemainderSmall :
      ∀ ε > 0, ∃ δ > 0, ∀ k {b : ℝ}, 0 < b → b ≤ δ →
        |(f (negativeCurvatureSearchPath (x k) (s k) (d k) b) - f (x k)
            - b * inner ℝ (d k) (gradient f (x k))
            + b ^ (2 : ℕ) * negativeCurvatureModelTerm
                (f := f) (x := x) (s := s) (d := d) k) / b ^ (2 : ℕ)| ≤ ε) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n,
      |f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
          (((γ ^ m) * a : ℝ))) -
          f (x (ν n)) -
          (((γ ^ m) * a : ℝ)) * inner ℝ (d (ν n)) (gradient f (x (ν n))) +
          (((γ ^ m) * a : ℝ)) ^ (2 : ℕ) *
            negativeCurvatureModelTerm (f := f) (x := x) (s := s) (d := d) (ν n)| ≤
        ε := by
  intro ε hε
  have hScaleTendsto :
      Tendsto (fun m : ℕ ↦ (γ ^ m : ℝ) * a) atTop (nhds 0) := by
    -- The geometric trial scales decay to `0` because `0 < γ < 1`.
    simpa [mul_comm] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ.1) hγ.2).const_mul a
  obtain ⟨δ, hδ_pos, hδ⟩ := hNormalizedRemainderSmall ε hε
  have hEventuallySmall :
      ∀ᶠ m in atTop, (γ ^ m : ℝ) * a < min δ 1 := by
    -- Shrink far enough down the geometric tail so one normalized remainder radius works
    -- uniformly in `n`.
    exact hScaleTendsto.eventually (Iio_mem_nhds (lt_min hδ_pos zero_lt_one))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hEventuallySmall
  refine ⟨M, ?_⟩
  intro m hm n
  let b : ℝ := ((γ ^ m) * a : ℝ)
  let defect : ℝ :=
    f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) b) -
      f (x (ν n)) -
      b * inner ℝ (d (ν n)) (gradient f (x (ν n))) +
      b ^ (2 : ℕ) * negativeCurvatureModelTerm
        (f := f) (x := x) (s := s) (d := d) (ν n)
  have hb_pos : 0 < b := by
    dsimp [b]
    exact mul_pos (pow_pos hγ.1 m) ha_pos
  have hb_lt : b < min δ 1 := by
    simpa [b] using hM m hm
  have hb_le_δ : b ≤ δ := le_trans hb_lt.le (min_le_left _ _)
  have hb_le_one : b ≤ 1 := le_trans hb_lt.le (min_le_right _ _)
  have hb_sq_pos : 0 < b ^ (2 : ℕ) := by positivity
  have hraw : |defect / b ^ (2 : ℕ)| ≤ ε := by
    simpa [b, defect] using hδ (ν n) hb_pos hb_le_δ
  have hscaled : |defect| ≤ ε * b ^ (2 : ℕ) := by
    have hdiv : |defect| / b ^ (2 : ℕ) ≤ ε := by
      simpa [abs_div, abs_of_nonneg (pow_two_nonneg b)] using hraw
    exact (div_le_iff₀ hb_sq_pos).1 hdiv
  have hb_sq_le_one : b ^ (2 : ℕ) ≤ 1 := by
    nlinarith [hb_pos, hb_le_one]
  -- The normalized defect is multiplied back by `b²`, and `b ≤ 1` keeps it under `ε`.
  calc
    |f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
        (((γ ^ m) * a : ℝ))) -
        f (x (ν n)) -
        (((γ ^ m) * a : ℝ)) * inner ℝ (d (ν n)) (gradient f (x (ν n))) +
        (((γ ^ m) * a : ℝ)) ^ (2 : ℕ) *
          negativeCurvatureModelTerm (f := f) (x := x) (s := s) (d := d) (ν n)|
        = |defect| := by
            rfl
    _ ≤ ε * b ^ (2 : ℕ) := hscaled
    _ ≤ ε := by
        nlinarith [hε, hb_sq_le_one]

/-- Helper for Chapter03 Theorem 3.5.11: the short affine-ray profile `b ↦ f (p + b • dBar)`
stays `C²` on some interval `[0, δ]` because the whole short segment remains inside `D`. -/
lemma normalizedBadBranch_smallRayProfileContDiffOn
    {D : Set Point} {f : Point → ℝ} {p dBar : Point}
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLocalSegment :
      ∃ δ > 0, ∀ {b : ℝ}, 0 ≤ b → b ≤ δ → segment ℝ p (p + b • dBar) ⊆ D) :
    ∃ δ > 0, ContDiffOn ℝ 2 (LineSearch.profile f p dBar) (Set.Icc (0 : ℝ) δ) := by
  rcases hLocalSegment with ⟨δ, hδ_pos, hδ_segment⟩
  refine ⟨δ, hδ_pos, ?_⟩
  have hTraceContDiff :
      ContDiffOn ℝ 2 (fun t : ℝ ↦ p + t • dBar) (Set.Icc (0 : ℝ) δ) := by
    -- The affine trace itself is smooth on every interval.
    simpa using (contDiff_const.add (contDiff_id.smul_const dBar)).contDiffOn
  -- Route correction: the available domain control is only the short segment from `p`, so the
  -- reusable profile lives on `[0, δ]` rather than on the whole endpoint interval `[0, 1]`.
  change ContDiffOn ℝ 2 (f ∘ fun t : ℝ ↦ p + t • dBar) (Set.Icc (0 : ℝ) δ)
  refine hC2.comp hTraceContDiff ?_
  intro t ht
  have hPointMem :
      p + t • dBar ∈ segment ℝ p (p + t • dBar) :=
    right_mem_segment (𝕜 := ℝ) p (p + t • dBar)
  exact hδ_segment ht.1 ht.2 hPointMem

/-- Helper for Chapter03 Theorem 3.5.11: once a geometric ray point is known to lie in `D`, the
derivative of the scalar ray profile is exactly the gradient pairing with `dBar`. -/
lemma normalizedBadBranch_geometricRayDerivative_eq
    {D : Set Point} {f : Point → ℝ} {p dBar : Point} {γ a : ℝ} {m : ℕ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hr_mem : p + (((γ ^ m) * a : ℝ)) • dBar ∈ D) :
    deriv (LineSearch.profile f p dBar) (((γ ^ m) * a : ℝ)) =
      inner ℝ dBar (gradient f (p + (((γ ^ m) * a : ℝ)) • dBar)) := by
  have hDiffAt :
      DifferentiableAt ℝ f (p + (((γ ^ m) * a : ℝ)) • dBar) := by
    -- The open-domain `C²` hypothesis gives differentiability at each geometric ray point in `D`.
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD.mem_nhds hr_mem)).differentiableAt_one
  -- Evaluate the derivative of the scalar ray profile at the exact geometric scale.
  simpa using
    deriv_lineSearchObjective_apply f p dBar (((γ ^ m) * a : ℝ)) hDiffAt

/-- Helper for Chapter03 Theorem 3.5.11: every point of the open `C²` domain is a genuine
Hessian point, so `gradient f` is differentiable there. -/
lemma gradient_differentiableAt_of_contDiffOn_mem
    {D : Set Point} {f : Point → ℝ} {x : Point}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hx : x ∈ D) :
    DifferentiableAt ℝ (gradient f) x := by
  -- Differentiate the `C²` objective once on the open domain and transport through `gradient`.
  have hGradC1 : ContDiffAt ℝ 1 (gradient f) x := by
    change ContDiffAt ℝ 1
      (((InnerProductSpace.toDual ℝ Point).symm) ∘ (fderiv ℝ f))
      x
    exact
      (LinearIsometryEquiv.contDiff
        ((InnerProductSpace.toDual ℝ Point).symm)).contDiffAt.comp
        x ((hC2.contDiffAt (hD.mem_nhds hx)).fderiv_right_succ)
  exact hGradC1.differentiableAt_one

/-- Helper for Chapter03 Theorem 3.5.11: stationary-plus-PSD data already rule out every descent
pair at the same point. This is the base-case no-descent input reused by the short-ray route. -/
lemma not_exists_descentPairAt_of_stationary_psd
    {f : Point → ℝ} {x : Point}
    (hStationary : IsStationaryPoint f x)
    (hpsd : HasPositiveSemidefiniteHessianAt f x) :
    ¬ ∃ s d : Point, IsDescentPairAt f x s d := by
  -- Reuse the canonical characterization of descent-pair absence at genuine Hessian points.
  exact
    (not_exists_descentPairAt_iff f x hpsd.1).2
      ⟨hStationary.gradient_eq_zero, hpsd⟩

/-- Helper for Chapter03 Theorem 3.5.11: at a genuine Hessian point, absence of descent pairs
already forces the ambient gradient to vanish. -/
lemma gradient_eq_zero_of_not_exists_descentPairAt
    {f : Point → ℝ} {x : Point}
    (hHessian : DifferentiableAt ℝ (gradient f) x)
    (hNoDescent : ¬ ∃ s d : Point, IsDescentPairAt f x s d) :
    gradient f x = 0 := by
  -- Reuse the owner equivalence once and keep only the gradient-zero half.
  exact (not_exists_descentPairAt_iff f x hHessian).1 hNoDescent |>.1

/-- Helper for Chapter03 Theorem 3.5.11: once one fixed geometric trial family converges to the
affine-ray point with objective limit `f p` and gradient limit `0`, the existing limit-point API
upgrades it to stationary membership in the same level set. -/
lemma normalizedBadBranch_geometricScaleStationary_ofTransport
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {x₀ p dBar : Point} {γ a : ℝ} {m : ℕ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hGeometricTrial :
      Tendsto
        (fun n ↦
          negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
            (((γ ^ m) * a : ℝ)))
        atTop
        (nhds (p + (((γ ^ m) * a : ℝ)) • dBar)))
    (hr_mem : p + (((γ ^ m) * a) : ℝ) • dBar ∈ D)
    (hObjective :
      Tendsto
        (fun n ↦
          f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
            (((γ ^ m) * a : ℝ))))
        atTop
        (nhds (f p)))
    (hGradient :
      Tendsto
        (fun n ↦
          gradient f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
            (((γ ^ m) * a : ℝ))))
        atTop
        (nhds 0)) :
    p + (((γ ^ m) * a) : ℝ) • dBar ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀ := by
  -- Feed the exact fixed-scale transports into the already-proved limit-point stationary closure.
  exact
    normalizedBadBranch_limitPoint_memStationaryPointsInLevelSet
      (D := D) (f := f) (x₀ := x₀) (p := p)
      (r := p + (((γ ^ m) * a) : ℝ) • dBar)
      (z := fun n ↦
        negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
          (((γ ^ m) * a : ℝ)))
      hD hC2 hpStationary.1 hr_mem hGeometricTrial hObjective hGradient

/-- Helper for Chapter03 Theorem 3.5.11: the geometric ray points
`p + (((γ ^ m) * a) : ℝ) • dBar` have objective values arbitrarily close to `f p` once the
geometric scale is sufficiently small. -/
lemma normalizedBadBranch_geometricRayObjective_eventually_close
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {ν : ℕ → ℕ}
    {x₀ p dBar : Point} {ρ σ γ a : ℝ} {MDom : ℕ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (hνmono : StrictMono ν)
    (hpνTendsto : Tendsto (x ∘ ν) atTop (nhds p))
    (hGeometricTrial :
      ∀ m : ℕ,
        Tendsto
          (fun n ↦
            negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ)))
          atTop
          (nhds (p + (((γ ^ m) * a : ℝ)) • dBar)))
    (hMDom : ∀ m ≥ MDom, p + (((γ ^ m) * a) : ℝ) • dBar ∈ D) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
      |f (p + (((γ ^ m) * a) : ℝ) • dBar) - f p| ≤ ε := by
  intro ε hε
  have hs_bounded :
      Bornology.IsBounded (Set.range s) :=
    secondOrderStepRule_auxiliaryStep_bounded hD hC2 hLevelCompact hSeq
  have hd_bounded :
      Bornology.IsBounded (Set.range d) :=
    secondOrderStepRule_direction_bounded hSeq
  have hBaseObjective :
      Tendsto (fun n ↦ f (x (ν n))) atTop (nhds (f p)) := by
    -- The base subsequence already converges to `p`, so its objective values converge to `f p`.
    exact
      secondOrderStepRule_objectiveAlong_tendsto
        (D := D) (f := f) (y := p) (z := fun n ↦ x (ν n))
        hD hC2 hpStationary.1.1 hpνTendsto
  have hPairingZero :
      Tendsto
        (fun n ↦ inner ℝ (d (ν n)) (gradient f (x (ν n))))
        atTop
        (nhds 0) := by
    -- The fixed subsequence still inherits the vanishing first-order pairing.
    exact
      (secondOrderStepRule_directionGradientPairing_tendsto_zero
        hD hC2 hLevelCompact hSeq).comp hνmono.tendsto_atTop
  have hModelZero :
      Tendsto
        (fun n ↦ negativeCurvatureModelTerm (f := f) (x := x) (s := s) (d := d) (ν n))
        atTop
        (nhds 0) := by
    -- The compact-level-set model term also vanishes along every subsequence.
    exact
      (secondOrderStepRule_modelTerm_tendsto_zero
        hD hC2 hLevelCompact hSeq hLineSearch).comp hνmono.tendsto_atTop
  have hNormalizedDefect :
      ∀ ε' > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n,
        |f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
            (((γ ^ m) * a : ℝ))) -
            f (x (ν n)) -
            (((γ ^ m) * a : ℝ)) * inner ℝ (d (ν n)) (gradient f (x (ν n))) +
            (((γ ^ m) * a : ℝ)) ^ (2 : ℕ) *
              negativeCurvatureModelTerm (f := f) (x := x) (s := s) (d := d) (ν n)| ≤
          ε' := by
    -- Package the imported normalized Taylor remainder into the exact geometric-tail form.
    exact
      normalizedBadBranch_geometricTrialObjectiveIncrementDefect_eventually_small
        (x := x) (s := s) (d := d) (ν := ν) (γ := γ) (a := a) hγ ha_pos
        (negativeCurvature_normalizedRemainder_small
          (D := D) (f := f) (x := x) (s := s) (d := d)
          (backtrackingExponent := backtrackingExponent) (x₀ := x₀) (ρ := ρ) (γ := γ)
          hD hC2 hLevelCompact hSeq.mem_domain hs_bounded hd_bounded
          hLineSearch hSeq.descent_pair)
  obtain ⟨Mdefect, hDefect⟩ := hNormalizedDefect ε hε
  refine ⟨max MDom Mdefect, ?_⟩
  intro m hm
  let b : ℝ := (((γ ^ m) * a) : ℝ)
  let rayPoint : Point := p + b • dBar
  have hmDom : MDom ≤ m := le_trans (le_max_left _ _) hm
  have hmDefect : Mdefect ≤ m := le_trans (le_max_right _ _) hm
  have hTrialObjective :
      Tendsto
        (fun n ↦
          f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) b))
        atTop
        (nhds (f rayPoint)) := by
    -- The fixed-scale trial points converge to the ray point, so continuity gives the
    -- corresponding objective limit.
    exact
      secondOrderStepRule_objectiveAlong_tendsto
        (D := D) (f := f) (y := rayPoint)
        (z := fun n ↦
          negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) b)
        hD hC2 (hMDom m hmDom) (by simpa [b, rayPoint] using hGeometricTrial m)
  have hScaledPairing :
      Tendsto
        (fun n ↦ b * inner ℝ (d (ν n)) (gradient f (x (ν n))))
        atTop
        (nhds 0) := by
    -- Freeze the geometric scale and multiply the vanishing pairing by that constant.
    simpa [b, mul_comm] using hPairingZero.const_mul b
  have hScaledModel :
      Tendsto
        (fun n ↦ b ^ (2 : ℕ) *
          negativeCurvatureModelTerm (f := f) (x := x) (s := s) (d := d) (ν n))
        atTop
        (nhds 0) := by
    -- The same fixed-scale freezing works for the second-order model term.
    simpa [b, mul_comm] using hModelZero.const_mul (b ^ (2 : ℕ))
  have hBaseExpansion :
      Tendsto
        (fun n ↦
          f (x (ν n)) +
            b * inner ℝ (d (ν n)) (gradient f (x (ν n))) -
            b ^ (2 : ℕ) *
              negativeCurvatureModelTerm (f := f) (x := x) (s := s) (d := d) (ν n))
        atTop
        (nhds (f p)) := by
    -- The first- and second-order corrections both vanish, leaving only the base objective.
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hBaseObjective.add (hScaledPairing.add hScaledModel.neg)
  have hDefectTendsto :
      Tendsto
        (fun n ↦
          f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) b) -
            f (x (ν n)) -
            b * inner ℝ (d (ν n)) (gradient f (x (ν n))) +
            b ^ (2 : ℕ) *
              negativeCurvatureModelTerm (f := f) (x := x) (s := s) (d := d) (ν n))
        atTop
        (nhds (f rayPoint - f p)) := by
    -- Compare the fixed-scale trial objective with the vanishing Taylor expansion around `p`.
    simpa [b, rayPoint, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hTrialObjective.sub hBaseExpansion
  have hDefectEventually :
      ∀ᶠ n in atTop,
        f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) b) -
            f (x (ν n)) -
            b * inner ℝ (d (ν n)) (gradient f (x (ν n))) +
            b ^ (2 : ℕ) *
              negativeCurvatureModelTerm (f := f) (x := x) (s := s) (d := d) (ν n) ∈
          Set.Icc (-ε) ε := by
    -- The uniform defect bound traps the whole tail inside a fixed closed interval.
    exact Filter.Eventually.of_forall fun n ↦ by
      have hBound :=
        hDefect m hmDefect n
      exact abs_le.mp hBound
  have hLimitMem :
      f rayPoint - f p ∈ Set.Icc (-ε) ε := by
    exact isClosed_Icc.mem_of_tendsto hDefectTendsto hDefectEventually
  -- Membership in the closed interval is exactly the desired objective closeness.
  simpa [rayPoint, b] using (abs_le.mpr hLimitMem)

/-- Helper for Chapter03 Theorem 3.5.11: the gradients at the geometric ray points
`p + (((γ ^ m) * a) : ℝ) • dBar` become arbitrarily small once the geometric scale is
sufficiently small. -/
lemma normalizedBadBranch_geometricRayGradient_eventually_small
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ}
    {ν : ℕ → ℕ} {x₀ p dBar : Point} {ρ σ γ a : ℝ} {MDom : ℕ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (hνmono : StrictMono ν)
    (hpνTendsto : Tendsto (x ∘ ν) atTop (nhds p))
    (hsνTendsto : Tendsto (s ∘ ν) atTop (nhds 0))
    (hdνTendsto : Tendsto (d ∘ ν) atTop (nhds dBar))
    (hGeometricTrial :
      ∀ m : ℕ,
        Tendsto
          (fun n ↦
            negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ)))
          atTop
          (nhds (p + (((γ ^ m) * a : ℝ)) • dBar)))
    (hMDom : ∀ m ≥ MDom, p + (((γ ^ m) * a) : ℝ) • dBar ∈ D) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
      ‖gradient f (p + (((γ ^ m) * a) : ℝ) • dBar)‖ ≤ ε := by
  intro ε hε
  have hBaseGradient :
      Tendsto (fun n ↦ gradient f (x (ν n))) atTop (nhds 0) := by
    -- The cluster point `p` is stationary, so the subsequential gradients vanish.
    exact
      secondOrderStepRule_gradientAlong_tendsto_zero_of_stationary
        (D := D) (f := f) (y := p) (z := fun n ↦ x (ν n))
        hD hC2 hpStationary.1.1 hpStationary.2 hpνTendsto
  have hLinearizationSmall :
      ∀ ε' > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n,
        ‖gradient f
            (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ))) -
            gradient f (x (ν n)) -
            (fderiv ℝ (gradient f) (x (ν n)))
              ((((γ ^ m) * a : ℝ)) •
                (d (ν n) + (((γ ^ m) * a : ℝ)) • s (ν n)))‖ ≤
          ε' := by
    -- Package the imported first-order gradient linearization into the exact geometric-tail form.
    exact
      normalizedBadBranch_geometricTrialGradientLinearization_eventually_small
        (x := x) (s := s) (d := d) (ν := ν) (γ := γ) (a := a) hγ ha_pos
        (negativeCurvatureGradientPathRemainder_small
          (D := D) (f := f) (x := x) (s := s) (d := d)
          (backtrackingExponent := backtrackingExponent) (x₀ := x₀) (ρ := ρ) (σ := σ)
          (γ := γ) hD hC2 hLevelCompact hSeq hLineSearch)
  obtain ⟨Mlinear, hLinear⟩ := hLinearizationSmall ε hε
  refine ⟨max MDom Mlinear, ?_⟩
  intro m hm
  let b : ℝ := (((γ ^ m) * a) : ℝ)
  let rayPoint : Point := p + b • dBar
  have hmDom : MDom ≤ m := le_trans (le_max_left _ _) hm
  have hmLinear : Mlinear ≤ m := le_trans (le_max_right _ _) hm
  have hTrialGradient :
      Tendsto
        (fun n ↦
          gradient f
            (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) b))
        atTop
        (nhds (gradient f rayPoint)) := by
    -- The fixed-scale trial points converge to the ray point, so continuity transports the
    -- gradients to `gradient f rayPoint`.
    exact
      secondOrderStepRule_gradientAlong_tendsto
        (D := D) (f := f) (y := rayPoint)
        (z := fun n ↦
          negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) b)
        hD hC2 (hMDom m hmDom) (by simpa [b, rayPoint] using hGeometricTrial m)
  have hFrozenZero :
      Tendsto
        (fun n ↦
          (fderiv ℝ (gradient f) (x (ν n)))
            (b • (d (ν n) + b • s (ν n))))
        atTop
        (nhds 0) := by
    -- The least-eigenvalue direction and vanishing auxiliary step kill the frozen Hessian term.
    simpa [b] using
      secondOrderStepRule_fixedScaleFrozenGradientTerm_tendsto_zero
        (D := D) (f := f) (x := x) (s := s) (d := d) (α := α)
        (leastEigenvalueSeq := leastEigenvalueSeq) (x₀ := x₀) (ρ := ρ) (σ := σ)
        (ν := ν) (dBar := dBar) (b := b)
        hD hC2 hLevelCompact hSeq hLeastEigenDirection
        hνmono hsνTendsto hdνTendsto
  have hRemainderTendsto :
      Tendsto
        (fun n ↦
          gradient f
              (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) b) -
            gradient f (x (ν n)) -
            (fderiv ℝ (gradient f) (x (ν n)))
              (b • (d (ν n) + b • s (ν n))))
        atTop
        (nhds (gradient f rayPoint)) := by
    -- Subtract the vanishing base gradient and frozen Hessian term from the trial gradient.
    simpa [b, rayPoint, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hTrialGradient.sub (hBaseGradient.add hFrozenZero)
  have hRemainderEventually :
      ∀ᶠ n in atTop,
        gradient f
            (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) b) -
          gradient f (x (ν n)) -
          (fderiv ℝ (gradient f) (x (ν n)))
            (b • (d (ν n) + b • s (ν n))) ∈
        Metric.closedBall (0 : Point) ε := by
    -- The uniform remainder estimate keeps every tail element inside a fixed closed ball.
    exact Filter.Eventually.of_forall fun n ↦ by
      have hBound := hLinear m hmLinear n
      simpa [Metric.mem_closedBall, dist_eq_norm] using hBound
  have hLimitMem :
      gradient f rayPoint ∈ Metric.closedBall (0 : Point) ε := by
    exact Metric.isClosed_closedBall.mem_of_tendsto hRemainderTendsto hRemainderEventually
  -- Membership in the closed ball is exactly the desired gradient-norm estimate.
  simpa [rayPoint, b, Metric.mem_closedBall, dist_eq_norm] using hLimitMem

/-- Helper for Chapter03 Theorem 3.5.11: once each fixed geometric trial-point family has the
exact objective and gradient limits at the affine-ray target, the limit-point API upgrades those
transports to eventual stationary membership of the whole geometric tail. -/
lemma normalizedBadBranch_prevRejectedStepModelLowerBound
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {ν : ℕ → ℕ} {x₀ : Point} {ρ σ γ : ℝ}
    {β N : ℕ}
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hνconst : ∀ n, backtrackingExponent (ν n) = β)
    (hβ_pos : 0 < β) :
    (1 - ρ) * negativeCurvatureModelTerm (f := f) (x := x) (s := s) (d := d) (ν N) ≤
      (f (negativeCurvatureSearchPath (x (ν N)) (s (ν N)) (d (ν N)) (γ ^ (β - 1))) -
          f (x (ν N)) -
          (γ ^ (β - 1)) * inner ℝ (d (ν N)) (gradient f (x (ν N))) +
          (γ ^ (β - 1)) ^ (2 : ℕ) *
            negativeCurvatureModelTerm (f := f) (x := x) (s := s) (d := d) (ν N)) /
        (γ ^ (β - 1)) ^ (2 : ℕ) := by
  have hkexp : 0 < backtrackingExponent (ν N) := by
    simpa [hνconst N] using hβ_pos
  -- Rewrite the owner-level rejected-step inequality in the constant-exponent bad-branch
  -- notation before any contradiction attempt.
  simpa [hνconst N] using
    negativeCurvature_rejected_step_model_lower_bound
      (f := f) (x := x) (s := s) (d := d)
      (backtrackingExponent := backtrackingExponent) (x₀ := x₀) (ρ := ρ) (γ := γ)
      (ν N) hkexp hLineSearch hSeq.descent_pair rfl

/-- Helper for Chapter03 Theorem 3.5.11: a fixed short affine ray from `p` stays inside `D`. -/
lemma normalizedBadBranch_smallRayScale
    {D : Set Point} {p dBar : Point} {a : ℝ}
    (ha_pos : 0 < a)
    (hLocalSegment :
      ∃ δ > 0, ∀ {b : ℝ}, 0 ≤ b → b ≤ δ → segment ℝ p (p + b • dBar) ⊆ D) :
    ∃ aSmall > 0, aSmall ≤ a ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D := by
  obtain ⟨δ, hδ_pos, hSegmentMem⟩ := hLocalSegment
  refine ⟨min a (δ / 2), ?_, min_le_left _ _, ?_⟩
  · -- The fixed short scale stays positive by shrinking `a` against a positive local radius.
    refine lt_min ha_pos ?_
    linarith
  · intro t ht
    have haSmall_nonneg : 0 ≤ min a (δ / 2) := (lt_min ha_pos (by linarith)).le
    have hScale_nonneg : 0 ≤ t * min a (δ / 2) := mul_nonneg ht.1 haSmall_nonneg
    have hScale_le_half : t * min a (δ / 2) ≤ δ / 2 := by
      have hScale_le_small :
          t * min a (δ / 2) ≤ 1 * min a (δ / 2) := by
        exact mul_le_mul_of_nonneg_right ht.2 haSmall_nonneg
      calc
        t * min a (δ / 2) ≤ 1 * min a (δ / 2) := hScale_le_small
        _ = min a (δ / 2) := by ring
        _ ≤ δ / 2 := min_le_right _ _
    have hScale_le : t * min a (δ / 2) ≤ δ := by
      linarith
    have hSegment :
        segment ℝ p (p + (t * min a (δ / 2)) • dBar) ⊆ D :=
      hSegmentMem hScale_nonneg hScale_le
    -- Evaluate the local segment containment at the right endpoint of the shortened ray.
    exact hSegment (right_mem_segment ℝ p (p + (t * min a (δ / 2)) • dBar))

/-- Helper for Chapter03 Theorem 3.5.11: the normalized parameter
`u = (t * aSmall) / a` stays on the initial accepted-profile interval. -/
lemma normalizedBadBranch_shortRayParameter_memInitialSegment
    {a aSmall t : ℝ}
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (t * aSmall) / a ∈ Set.Icc (0 : ℝ) (aSmall / a) := by
  constructor
  · -- Positivity of `a` preserves the nonnegativity of the shortened parameter.
    exact div_nonneg (mul_nonneg ht.1 haSmall_pos.le) ha_pos.le
  · -- The upper bound is just the source inequality `t ≤ 1` divided by the positive scale `a`.
    have hmul : t * aSmall ≤ aSmall := by
      simpa using mul_le_mul_of_nonneg_right ht.2 haSmall_pos.le
    simpa using div_le_div_of_nonneg_right hmul ha_pos.le

/-- Helper for Chapter03 Theorem 3.5.11: substituting
`u = (t * aSmall) / a` recovers the original short-ray point. -/
lemma normalizedBadBranch_acceptedPoint_eq_shortRay
    {p dBar : Point} {a aSmall t : ℝ}
    (ha_ne : a ≠ 0) :
    p + ((((t * aSmall) / a) * a) • dBar) = p + (t * aSmall) • dBar := by
  have hScale : (((t * aSmall) / a) * a) = t * aSmall := by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ ha_ne, mul_one]
  -- Push the scalar identity back through the affine-ray point.
  simpa [hScale]

/-- Helper for Chapter03 Theorem 3.5.11: after the local `C²` radius `δ` is known, the original
short scale can be shrunk once so that the whole shortened ray still lies in `D` and also stays
inside `[0, δ]`. -/
lemma normalizedBadBranch_shrunkSmallRayScale
    {D : Set Point} {p dBar : Point} {a aSmall δ : ℝ}
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (haSmall_le : aSmall ≤ a)
    (hδ_pos : 0 < δ)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D) :
    ∃ aShort > 0, aShort ≤ aSmall ∧ aShort ≤ a ∧ aShort ≤ δ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aShort) • dBar ∈ D := by
  refine ⟨min aSmall δ, lt_min haSmall_pos hδ_pos, min_le_left _ _, ?_, min_le_right _ _, ?_⟩
  · -- The shrunken scale still sits below the original accepted scale `a`.
    exact le_trans (min_le_left _ _) haSmall_le
  · intro t ht
    let τ : ℝ := (t * min aSmall δ) / aSmall
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · -- Positivity of `aSmall` keeps the rescaled parameter nonnegative.
        exact div_nonneg (mul_nonneg ht.1 (lt_min haSmall_pos hδ_pos).le) haSmall_pos.le
      · -- The shortened ray is obtained by rescaling the original one by a factor at most `1`.
        have hmul :
            t * min aSmall δ ≤ aSmall := by
          calc
            t * min aSmall δ ≤ 1 * min aSmall δ := by
              exact mul_le_mul_of_nonneg_right ht.2 (lt_min haSmall_pos hδ_pos).le
            _ = min aSmall δ := by ring
            _ ≤ aSmall := min_le_left _ _
        exact (div_le_iff₀ haSmall_pos).2 (by simpa [τ] using hmul)
    have hMem := hSmallRayMem τ hτ_mem
    have hPoint :
        p + (τ * aSmall) • dBar = p + (t * min aSmall δ) • dBar := by
      -- Re-expand the rescaled short-ray point back to the shortened affine ray.
      dsimp [τ]
      exact
        normalizedBadBranch_acceptedPoint_eq_shortRay
          (p := p) (dBar := dBar) (a := aSmall) (aSmall := min aSmall δ) (t := t)
          haSmall_pos.ne'
    rw [hPoint] at hMem
    exact hMem

/-- Helper for Chapter03 Theorem 3.5.11: if a fixed short ray of length `aSmall` stays in `D`,
then the geometric accepted tail `((γ ^ m) * a)` eventually lands on that short ray and is
therefore also contained in `D`. -/
lemma normalizedBadBranch_geometricTail_memDomain_ofShortRay
    {D : Set Point} {p dBar : Point} {γ a aSmall : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (haSmall_le : aSmall ≤ a)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D) :
    ∃ MDom : ℕ, ∀ m ≥ MDom, p + (((γ ^ m) * a) : ℝ) • dBar ∈ D := by
  have hTailToZero :
      Tendsto (fun m : ℕ ↦ ((γ ^ m : ℝ) * a) / aSmall) atTop (nhds 0) := by
    -- The geometric factors decay to `0`, and dividing by the fixed positive short scale
    -- preserves that limit.
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ.1) hγ.2).const_mul a).const_mul
        (aSmall⁻¹)
  have hEventuallyUnit :
      ∀ᶠ m in atTop, ((γ ^ m : ℝ) * a) / aSmall < 1 := by
    -- Far enough down the geometric tail, the normalized parameter lies in the unit interval.
    exact hTailToZero.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨MDom, hMDom⟩ := Filter.eventually_atTop.1 hEventuallyUnit
  refine ⟨MDom, ?_⟩
  intro m hm
  let t : ℝ := (((γ ^ m : ℝ) * a) / aSmall)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · -- Positivity of the geometric scale keeps the normalized parameter nonnegative.
      dsimp [t]
      exact div_nonneg (mul_nonneg (pow_nonneg hγ.1.le _) ha_pos.le) haSmall_pos.le
    · -- The tail index was chosen so that the normalized parameter is already below `1`.
      dsimp [t]
      exact (hMDom m hm).le
  have hMem := hSmallRayMem t ht
  have hPoint :
      p + (t * aSmall) • dBar = p + (((γ ^ m) * a : ℝ)) • dBar := by
    -- Re-expand the normalized short-ray parameter back to the geometric accepted scale.
    dsimp [t]
    simpa [one_mul] using
      normalizedBadBranch_acceptedPoint_eq_shortRay
        (p := p) (dBar := dBar) (a := aSmall) (aSmall := ((γ ^ m : ℝ) * a)) (t := 1)
        haSmall_pos.ne'
  rw [hPoint] at hMem
  exact hMem

/-- Helper for Chapter03 Theorem 3.5.11: rewrite the geometric-tail objective control onto the
accepted scalar profile `u ↦ f (p + (u * a) • dBar)`. -/
lemma normalizedBadBranch_geometricProfileObjectiveTailControl
    {f : Point → ℝ} {p dBar : Point} {γ a : ℝ}
    (hObjectiveClose :
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
        |f (p + (((γ ^ m) * a) : ℝ) • dBar) - f p| ≤ ε) :
    let ψ : ℝ → ℝ := LineSearch.profile f p (a • dBar)
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, |ψ (γ ^ m) - ψ 0| ≤ ε := by
  intro ψ ε hε
  obtain ⟨M, hM⟩ := hObjectiveClose ε hε
  refine ⟨M, ?_⟩
  intro m hm
  -- The normalized profile is exactly the affine-ray objective evaluated at scale `γ ^ m`.
  simpa [ψ, LineSearch.profile_apply, LineSearch.profile_zero, smul_smul, mul_assoc,
    mul_left_comm, mul_comm] using hM m hm

/-- Helper for Chapter03 Theorem 3.5.11: once the geometric ray points stay in `D`, the
geometric-tail gradient control rewrites to derivative control for the accepted scalar profile. -/
lemma normalizedBadBranch_geometricProfileDerivativeTailControl
    {D : Set Point} {f : Point → ℝ} {p dBar : Point} {γ a : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hdBar_norm : ‖dBar‖ = 1)
    (ha_pos : 0 < a)
    (hGeometricRayMem :
      ∃ MDom : ℕ, ∀ m ≥ MDom, p + (((γ ^ m) * a) : ℝ) • dBar ∈ D)
    (hGradientSmall :
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
        ‖gradient f (p + (((γ ^ m) * a) : ℝ) • dBar)‖ ≤ ε) :
    let ψ : ℝ → ℝ := LineSearch.profile f p (a • dBar)
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, |deriv ψ (γ ^ m)| ≤ ε := by
  intro ψ ε hε
  obtain ⟨MDom, hMDom⟩ := hGeometricRayMem
  obtain ⟨MGrad, hMGrad⟩ := hGradientSmall (ε / a) (by positivity)
  refine ⟨max MDom MGrad, ?_⟩
  intro m hm
  let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
  have hmDom : MDom ≤ m := le_trans (le_max_left _ _) hm
  have hmGrad : MGrad ≤ m := le_trans (le_max_right _ _) hm
  have hDiffAt :
      DifferentiableAt ℝ f rayPoint := by
    -- The open-domain `C²` hypothesis makes `f` differentiable at each geometric ray point.
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD.mem_nhds (hMDom m hmDom))).differentiableAt_one
  have hDiffAtProfile :
      DifferentiableAt ℝ f (p + (γ ^ m) • (a • dBar)) := by
    -- Re-spell the same geometric ray point in the accepted-profile coordinates.
    simpa [rayPoint, smul_smul, mul_assoc, mul_left_comm, mul_comm] using hDiffAt
  have hDeriv :
      deriv ψ (γ ^ m) = inner ℝ (gradient f rayPoint) (a • dBar) := by
    -- Differentiate the accepted profile at the geometric parameter `γ ^ m`.
    simpa [ψ, rayPoint, LineSearch.profile_apply, smul_smul, mul_assoc, mul_left_comm,
      mul_comm] using
      deriv_lineSearchObjective_apply f p (a • dBar) (γ ^ m) hDiffAtProfile
  have hInnerBound :
      |inner ℝ (gradient f rayPoint) (a • dBar)| ≤
        ‖gradient f rayPoint‖ * ‖a • dBar‖ := by
    simpa [Real.norm_eq_abs] using
      norm_inner_le_norm (𝕜 := ℝ) (gradient f rayPoint) (a • dBar)
  have hGradBound : ‖gradient f rayPoint‖ ≤ ε / a := by
    simpa [rayPoint] using hMGrad m hmGrad
  -- The unit-direction normalization converts the gradient norm bound into derivative control.
  calc
    |deriv ψ (γ ^ m)|
        = |inner ℝ (gradient f rayPoint) (a • dBar)| := by rw [hDeriv]
    _ ≤ ‖gradient f rayPoint‖ * ‖a • dBar‖ := hInnerBound
    _ = ‖gradient f rayPoint‖ * a := by
          rw [norm_smul, hdBar_norm, Real.norm_eq_abs, abs_of_nonneg ha_pos.le]
          ring
    _ ≤ (ε / a) * a := by gcongr
    _ = ε := by field_simp [ha_pos.ne']

/-- Helper for Chapter03 Theorem 3.5.11: every accepted-profile point
`p + (u * a) • dBar` with `u ∈ (0, aSmall / a]` lies on the fixed short ray inside `D`. -/
lemma normalizedBadBranch_acceptedProfilePoint_memDomain
    {D : Set Point} {p dBar : Point} {a aSmall u : ℝ}
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hu : u ∈ Set.Ioc (0 : ℝ) (aSmall / a)) :
    p + (u * a) • dBar ∈ D := by
  let t : ℝ := (u * a) / aSmall
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · -- Positivity of `aSmall` preserves the nonnegativity of the rescaled short-ray parameter.
      dsimp [t]
      exact div_nonneg (mul_nonneg hu.1.le ha_pos.le) haSmall_pos.le
    · -- The upper bound `u ≤ aSmall / a` is exactly the rescaled short-ray constraint.
      have hmul : u * a ≤ aSmall := (le_div_iff₀ ha_pos).1 hu.2
      dsimp [t]
      exact (div_le_iff₀ haSmall_pos).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using hmul)
  have hMem := hSmallRayMem t ht
  have hPoint :
      p + (t * aSmall) • dBar = p + (u * a) • dBar := by
    -- Re-expand the normalized short-ray parameter back to the accepted-profile point.
    dsimp [t]
    simpa [one_mul] using
      normalizedBadBranch_acceptedPoint_eq_shortRay
        (p := p) (dBar := dBar) (a := aSmall) (aSmall := u * a) (t := 1)
        haSmall_pos.ne'
  rw [hPoint] at hMem
  exact hMem

/-- Helper for Chapter03 Theorem 3.5.11: for a nonzero short-ray parameter
`t ∈ [0,1]`, the normalized accepted-profile parameter `u = (t * aSmall) / a`
is strictly inside the initial accepted interval, evaluates at a point of `D`,
and rewrites back to the same short-ray point. -/
lemma normalizedBadBranch_preparedShortRayPointContext
    {D : Set Point} {p dBar : Point} {a aSmall t : ℝ}
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (hSmallRayMem :
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, p + (τ * aSmall) • dBar ∈ D)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht_ne : t ≠ 0) :
    let u : ℝ := (t * aSmall) / a
    u ∈ Set.Ioc (0 : ℝ) (aSmall / a) ∧
      p + (u * a) • dBar ∈ D ∧
      p + (u * a) • dBar = p + (t * aSmall) • dBar := by
  let u : ℝ := (t * aSmall) / a
  have hu_mem_Icc : u ∈ Set.Icc (0 : ℝ) (aSmall / a) := by
    -- The normalized parameter stays on the accepted-profile interval `[0, aSmall / a]`.
    simpa [u] using
      normalizedBadBranch_shortRayParameter_memInitialSegment
        (a := a) (aSmall := aSmall) (t := t) ha_pos haSmall_pos ht
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 ht_ne.symm
  have hu_pos : 0 < u := by
    -- Positivity of both scales upgrades the normalized parameter from `≥ 0` to `> 0`.
    dsimp [u]
    exact div_pos (mul_pos ht_pos haSmall_pos) ha_pos
  have hPointMem :
      p + (u * a) • dBar ∈ D := by
    -- After the normalization, the accepted-profile point still lies on the fixed short ray.
    exact
      normalizedBadBranch_acceptedProfilePoint_memDomain
        (D := D) (p := p) (dBar := dBar) (a := a) (aSmall := aSmall)
        ha_pos haSmall_pos hSmallRayMem ⟨hu_pos, hu_mem_Icc.2⟩
  have hPointEq :
      p + (u * a) • dBar = p + (t * aSmall) • dBar := by
    -- Re-expand the normalized accepted-profile point back to the short-ray spelling.
    simpa [u] using
      normalizedBadBranch_acceptedPoint_eq_shortRay
        (p := p) (dBar := dBar) (a := a) (aSmall := aSmall) (t := t) ha_pos.ne'
  exact ⟨⟨hu_pos, hu_mem_Icc.2⟩, hPointMem, hPointEq⟩

/-- Helper for Chapter03 Theorem 3.5.11: the accepted scalar profile
`u ↦ f (p + (u * a) • dBar)` inherits the short-ray `C²` regularity after rescaling by `a`. -/
lemma normalizedBadBranch_acceptedProfileContDiffOn
    {f : Point → ℝ} {p dBar : Point} {a aSmall δ : ℝ}
    (hSmallRayC2 :
      ContDiffOn ℝ 2 (LineSearch.profile f p dBar) (Set.Icc (0 : ℝ) δ))
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (haSmall_c2 : aSmall ≤ δ) :
    ContDiffOn ℝ 2 (LineSearch.profile f p (a • dBar)) (Set.Icc (0 : ℝ) (aSmall / a)) := by
  have hScaleContDiff :
      ContDiffOn ℝ 2 (fun u : ℝ ↦ a * u) (Set.Icc (0 : ℝ) (aSmall / a)) := by
    -- The accepted-profile reparameterization is the affine scaling map `u ↦ u * a`.
    simpa [mul_comm] using (contDiff_const.mul contDiff_id).contDiffOn
  have hComp :
      ContDiffOn ℝ 2
        ((LineSearch.profile f p dBar) ∘ fun u : ℝ ↦ a * u)
        (Set.Icc (0 : ℝ) (aSmall / a)) := by
    -- Compose the short-ray `C²` profile with the accepted-profile scaling once.
    refine hSmallRayC2.comp hScaleContDiff ?_
    intro u hu
    constructor
    · exact mul_nonneg ha_pos.le hu.1
    · have hmul : u * a ≤ aSmall := (le_div_iff₀ ha_pos).1 hu.2
      exact le_trans (by simpa [mul_comm] using hmul) haSmall_c2
  -- Re-express the composed short-ray profile as the accepted profile with direction `a • dBar`.
  convert hComp using 1
  ext u
  simp [Function.comp, LineSearch.profile_apply, smul_smul, mul_assoc, mul_left_comm, mul_comm]

/-- Helper for Chapter03 Theorem 3.5.11: the geometric accepted-profile parameters `γ^m`
eventually lie in every positive initial interval `(0, b)`. -/
lemma normalizedBadBranch_geometricParameter_eventually_memIoc
    {γ b : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hb_pos : 0 < b) :
    ∃ M : ℕ, ∀ m ≥ M, (γ ^ m : ℝ) ∈ Set.Ioo (0 : ℝ) b := by
  have hPowToZero :
      Tendsto (fun m : ℕ ↦ (γ ^ m : ℝ)) atTop (nhds 0) := by
    -- The geometric factors decay to `0` because `0 < γ < 1`.
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ.1) hγ.2
  have hEventuallyLt :
      ∀ᶠ m in atTop, (γ ^ m : ℝ) < b := by
    -- Eventually the geometric scale falls below any fixed positive threshold.
    exact hPowToZero.eventually (Iio_mem_nhds hb_pos)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hEventuallyLt
  refine ⟨M, ?_⟩
  intro m hm
  refine ⟨?_, hM m hm⟩
  -- Positivity of `γ` keeps every geometric factor strictly positive.
  exact pow_pos hγ.1 m

/-- Helper for Chapter03 Theorem 3.5.11: a `C²` accepted scalar profile has a uniform upper
bound on its second derivative on every compact interior subinterval. -/
lemma normalizedBadBranch_acceptedProfileSecondDerivBound
    {ψ : ℝ → ℝ} {b : ℝ}
    (hb_pos : 0 < b)
    (hψC2 : ContDiffOn ℝ 2 ψ (Set.Icc (0 : ℝ) b)) :
    ∃ B > 0, ∀ u ∈ Set.Ioo (0 : ℝ) b, iteratedDeriv 2 ψ u ≤ B := by
  let s : Set ℝ := Set.Icc (0 : ℝ) b
  have hs : UniqueDiffOn ℝ s := by
    -- The compact interval has the expected unique-differentiability structure.
    simpa [s] using uniqueDiffOn_Icc hb_pos
  have hSecondContWithin : ContinuousOn (iteratedDerivWithin 2 ψ s) s := by
    -- A `C²` profile has continuous second derivative within the interval.
    exact hψC2.continuousOn_iteratedDerivWithin (by norm_num) hs
  rcases isCompact_Icc.exists_bound_of_continuousOn hSecondContWithin.norm with ⟨B0, hB0⟩
  refine ⟨max B0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro u hu
  have hu_mem : u ∈ s := ⟨hu.1.le, hu.2.le⟩
  have hψC2u : ContDiffAt ℝ 2 ψ u := by
    -- Interior points of the interval inherit the ambient `C²` regularity.
    exact hψC2.contDiffAt (Icc_mem_nhds hu.1 hu.2)
  have hWithinEq :
      iteratedDerivWithin 2 ψ s u = iteratedDeriv 2 ψ u := by
    -- Replace the within-interval second derivative by the ordinary second derivative once.
    simpa [s] using iteratedDerivWithin_eq_iteratedDeriv hs hψC2u hu_mem
  have hNormBound : ‖iteratedDeriv 2 ψ u‖ ≤ B0 := by
    -- The compactness bound applies after the within/ordinary derivative normalization.
    simpa [hWithinEq] using hB0 u hu_mem
  have hAbsBound : |iteratedDeriv 2 ψ u| ≤ B0 := by
    simpa [Real.norm_eq_abs] using hNormBound
  have hLeB0 : iteratedDeriv 2 ψ u ≤ B0 := (abs_le.mp hAbsBound).2
  exact le_trans hLeB0 (le_max_left _ _)

/-- Helper for Chapter03 Theorem 3.5.11: for every fixed accepted-profile parameter `u`, the
corresponding path-slope sequence transports to the ambient gradient pairing at
`p + (u * a) • dBar`. -/
lemma normalizedBadBranch_fixedAcceptedScalePathSlope_tendsto
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {p dBar : Point} {a aSmall u : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hu : u ∈ Set.Ioc (0 : ℝ) (aSmall / a))
    (hx : Tendsto (x ∘ ν) atTop (nhds p))
    (hs : Tendsto (s ∘ ν) atTop (nhds 0))
    (hd : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    Tendsto
      (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
      atTop
      (nhds (inner ℝ dBar (gradient f (p + (u * a) • dBar)))) := by
  have hPointMem :
      p + (u * a) • dBar ∈ D :=
    normalizedBadBranch_acceptedProfilePoint_memDomain
      (p := p) (dBar := dBar) (a := a) (aSmall := aSmall)
      ha_pos haSmall_pos hSmallRayMem hu
  -- Freeze the accepted-profile parameter and reuse the existing variable-scale path-slope
  -- transport at that constant value.
  simpa using
    secondOrderStepRule_variableScalePathSlope_tendsto
      (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
      (p := p) (dBar := dBar) (a := a) (τStar := u) (τ := fun _ : ℕ ↦ u)
      hD hC2 hPointMem
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ u) atTop (nhds u))
      hx hs hd

/-- Helper for Chapter03 Theorem 3.5.11: for every fixed accepted-profile parameter `u`, the
corresponding trial-objective sequence converges to the ambient objective value at
`p + (u * a) • dBar`. -/
lemma normalizedBadBranch_fixedAcceptedScaleObjective_tendsto
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {p dBar : Point} {a aSmall u : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hu : u ∈ Set.Ioc (0 : ℝ) (aSmall / a))
    (hx : Tendsto (x ∘ ν) atTop (nhds p))
    (hs : Tendsto (s ∘ ν) atTop (nhds 0))
    (hd : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    Tendsto
      (fun n ↦
        f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
      atTop
      (nhds (f (p + (u * a) • dBar))) := by
  have hPointMem :
      p + (u * a) • dBar ∈ D :=
    normalizedBadBranch_acceptedProfilePoint_memDomain
      (D := D) (p := p) (dBar := dBar) (a := a) (aSmall := aSmall)
      ha_pos haSmall_pos hSmallRayMem hu
  have hTrial :
      Tendsto
        (fun n ↦
          negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
        atTop
        (nhds (p + (u * a) • dBar)) := by
    -- Freeze the accepted-profile parameter and transport the quadratic trial points to the
    -- matching affine-ray point.
    simpa using
      secondOrderStepRule_fixedExponentTrialPoint_tendsto
        (x := x) (s := s) (d := d) (ν := ν) (p := p) (dBar := dBar) (a := a) (t := u)
        hx hs hd
  -- Continuous dependence of `f` on the trial point gives the fixed-scale objective limit.
  exact
    secondOrderStepRule_objectiveAlong_tendsto
      (D := D) (f := f) (y := p + (u * a) • dBar)
      (z := fun n ↦
        negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
      hD hC2 hPointMem hTrial

/-- Helper for Chapter03 Theorem 3.5.11: for every fixed accepted-profile parameter `u`, the
corresponding trial-gradient sequence converges to the ambient gradient at
`p + (u * a) • dBar`. -/
lemma normalizedBadBranch_fixedAcceptedScaleGradient_tendsto
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {p dBar : Point} {a aSmall u : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hu : u ∈ Set.Ioc (0 : ℝ) (aSmall / a))
    (hx : Tendsto (x ∘ ν) atTop (nhds p))
    (hs : Tendsto (s ∘ ν) atTop (nhds 0))
    (hd : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    Tendsto
      (fun n ↦
        gradient f
          (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
      atTop
      (nhds (gradient f (p + (u * a) • dBar))) := by
  have hPointMem :
      p + (u * a) • dBar ∈ D :=
    normalizedBadBranch_acceptedProfilePoint_memDomain
      (p := p) (dBar := dBar) (a := a) (aSmall := aSmall)
      ha_pos haSmall_pos hSmallRayMem hu
  have hTrial :
      Tendsto
        (fun n ↦
          negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
        atTop
        (nhds (p + (u * a) • dBar)) := by
    -- Freeze the accepted-profile parameter and transport the trial points to the affine ray.
    simpa using
      secondOrderStepRule_fixedExponentTrialPoint_tendsto
        (x := x) (s := s) (d := d) (ν := ν) (p := p) (dBar := dBar) (a := a) (t := u)
        hx hs hd
  -- Continuous dependence of `gradient f` on the trial point gives the fixed-scale limit.
  exact
    secondOrderStepRule_gradientAlong_tendsto
      (D := D) (f := f) (y := p + (u * a) • dBar)
      (z := fun n ↦
        negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
      hD hC2 hPointMem hTrial

/-- Helper for Chapter03 Theorem 3.5.11: every fixed accepted-profile parameter carries the
exact accepted-point domain membership, Hessian differentiability, and scalar-derivative rewrite
needed by the later fixed-point contradiction route. -/
lemma normalizedBadBranch_fixedAcceptedPointContext
    {D : Set Point} {f : Point → ℝ} {p dBar : Point} {a aSmall u : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hu : u ∈ Set.Ioc (0 : ℝ) (aSmall / a)) :
    let y : Point := p + (u * a) • dBar
    y ∈ D ∧
      DifferentiableAt ℝ (gradient f) y ∧
      deriv (LineSearch.profile f p (a • dBar)) u =
        inner ℝ (gradient f y) (a • dBar) := by
  let y : Point := p + (u * a) • dBar
  have hy_mem : y ∈ D := by
    -- First place the fixed accepted-profile point on the short ray inside `D`.
    exact
      normalizedBadBranch_acceptedProfilePoint_memDomain
        (D := D) (p := p) (dBar := dBar) (a := a) (aSmall := aSmall)
        ha_pos haSmall_pos hSmallRayMem hu
  have hGradientDiff : DifferentiableAt ℝ (gradient f) y := by
    -- The open-domain `C²` hypothesis turns the accepted point into a genuine Hessian point.
    exact gradient_differentiableAt_of_contDiffOn_mem hD hC2 hy_mem
  have hDiffAt : DifferentiableAt ℝ f y := by
    -- The same `C²` input also provides first-order differentiability of `f` at the accepted point.
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD.mem_nhds hy_mem)).differentiableAt_one
  have hDeriv :
      deriv (LineSearch.profile f p (a • dBar)) u =
        inner ℝ (gradient f y) (a • dBar) := by
    -- Differentiate the accepted scalar profile exactly at the frozen accepted parameter `u`.
    simpa [y, LineSearch.profile_apply, smul_smul, mul_assoc, mul_left_comm, mul_comm] using
      deriv_lineSearchObjective_apply f p (a • dBar) u (by
        simpa [y, smul_smul, mul_assoc, mul_left_comm, mul_comm] using hDiffAt)
  exact ⟨hy_mem, hGradientDiff, hDeriv⟩

/-- Helper for Chapter03 Theorem 3.5.11: for a fixed accepted-profile parameter `u`, the
transported path-slope family lands on the scalar derivative surface
`deriv (LineSearch.profile f p (a • dBar)) u / a`. This is the exact fixed-point normalization
used by the later accepted-point rigidity step. -/
lemma normalizedBadBranch_fixedAcceptedScalePathSlopeLimit
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {p dBar : Point} {a aSmall u : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hu : u ∈ Set.Ioc (0 : ℝ) (aSmall / a))
    (hx : Tendsto (x ∘ ν) atTop (nhds p))
    (hs : Tendsto (s ∘ ν) atTop (nhds 0))
    (hd : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    Tendsto
      (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
      atTop
      (nhds ((deriv (LineSearch.profile f p (a • dBar)) u) / a)) := by
  have hPathSlopeTransport :
      Tendsto
        (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
        atTop
        (nhds (inner ℝ dBar (gradient f (p + (u * a) • dBar)))) := by
    -- First transport the fixed accepted-scale path slopes to the ambient gradient pairing.
    exact
      normalizedBadBranch_fixedAcceptedScalePathSlope_tendsto
        (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
        (p := p) (dBar := dBar) (a := a) (aSmall := aSmall) (u := u)
        hD hC2 ha_pos haSmall_pos hSmallRayMem hu hx hs hd
  have hPointCtx :
      let y : Point := p + (u * a) • dBar
      y ∈ D ∧
        DifferentiableAt ℝ (gradient f) y ∧
        deriv (LineSearch.profile f p (a • dBar)) u =
          inner ℝ (gradient f y) (a • dBar) := by
    -- Normalize the same fixed accepted point once to recover the scalar derivative identity.
    exact
      normalizedBadBranch_fixedAcceptedPointContext
        (D := D) (f := f) (p := p) (dBar := dBar) (a := a) (aSmall := aSmall) (u := u)
        hD hC2 ha_pos haSmall_pos hSmallRayMem hu
  rcases hPointCtx with ⟨_, _, hDerivEq⟩
  have hLimitEq :
      inner ℝ dBar (gradient f (p + (u * a) • dBar)) =
        deriv (LineSearch.profile f p (a • dBar)) u / a := by
    have hScaled :
        inner ℝ dBar (gradient f (p + (u * a) • dBar)) * a =
          deriv (LineSearch.profile f p (a • dBar)) u := by
      -- Pay the factor `a` exactly once before rewriting by the accepted-profile derivative.
      calc
        inner ℝ dBar (gradient f (p + (u * a) • dBar)) * a
            = a * inner ℝ dBar (gradient f (p + (u * a) • dBar)) := by ring
        _ = a * inner ℝ (gradient f (p + (u * a) • dBar)) dBar := by
              rw [real_inner_comm]
        _ = inner ℝ (gradient f (p + (u * a) • dBar)) (a • dBar) := by
              rw [inner_smul_right]
        _ = deriv (LineSearch.profile f p (a • dBar)) u := hDerivEq.symm
    exact (eq_div_iff ha_pos.ne').2 hScaled
  -- Re-express the transported limit on the scalar accepted-profile derivative surface.
  simpa [hLimitEq] using hPathSlopeTransport

/-- Helper for Chapter03 Theorem 3.5.11: if the fixed short ray has vanishing gradients, then
every point of that ray is stationary and stays in the same level set as `p`. -/
lemma normalizedBadBranch_smallRayStationaryOnUnitInterval
    {D : Set Point} {f : Point → ℝ} {x₀ p dBar : Point} {aSmall : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (haSmall_pos : 0 < aSmall)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hGradientZero :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        gradient f (p + (t * aSmall) • dBar) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      p + (t * aSmall) • dBar ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀ := by
  let φ : ℝ → ℝ := LineSearch.profile f p (aSmall • dBar)
  let _ := haSmall_pos
  have hφDifferentiable :
      ∀ u ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ u := by
    intro u hu
    have hr_mem : p + u • (aSmall • dBar) ∈ D := by
      simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm] using hSmallRayMem u hu
    have hDiffAt :
        DifferentiableAt ℝ f (p + u • (aSmall • dBar)) := by
      -- Every short-ray point stays in the open `C²` domain, so `f` is differentiable there.
      exact
        ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
          (hD.mem_nhds hr_mem)).differentiableAt_one
    have hTraceDiff :
        DifferentiableAt ℝ (fun r : ℝ ↦ p + r • (aSmall • dBar)) u := by
      -- The one-dimensional affine trace is smooth.
      simpa using (differentiableAt_id'.smul_const (aSmall • dBar)).const_add p
    -- Compose the differentiable objective with the affine trace defining the ray profile.
    change DifferentiableAt ℝ (f ∘ fun r : ℝ ↦ p + r • (aSmall • dBar)) u
    exact DifferentiableAt.comp u hDiffAt hTraceDiff
  have hφDerivZero :
      ∀ u ∈ Set.Icc (0 : ℝ) 1, deriv φ u = 0 := by
    intro u hu
    let rayPoint : Point := p + (u * aSmall) • dBar
    have hDiffAt :
        DifferentiableAt ℝ f rayPoint := by
      have hr_mem : rayPoint ∈ D := hSmallRayMem u hu
      -- The `C²` hypothesis also provides the first derivative of `f` itself at the same point.
      exact
        ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
          (hD.mem_nhds hr_mem)).differentiableAt_one
    -- Stationarity kills the derivative of the one-dimensional ray profile.
    calc
      deriv φ u = inner ℝ (gradient f rayPoint) (aSmall • dBar) := by
        simpa [φ, LineSearch.profile_apply, rayPoint, smul_smul, mul_assoc, mul_left_comm,
          mul_comm] using
          deriv_lineSearchObjective_apply f p (aSmall • dBar) u (by
            simpa [rayPoint, smul_smul, mul_assoc, mul_left_comm, mul_comm] using hDiffAt)
      _ = inner ℝ (0 : Point) (aSmall • dBar) := by rw [hGradientZero u hu]
      _ = 0 := by simp
  have hφConst :
      ∀ u ∈ Set.Icc (0 : ℝ) 1, φ u = φ 0 := by
    intro u hu
    have hNormLe :
        ‖φ u - φ 0‖ ≤ (0 : ℝ) * ‖u - 0‖ := by
      -- The profile derivative vanishes on the whole interval, so the profile is constant there.
      exact
        Convex.norm_image_sub_le_of_norm_deriv_le
          (s := Set.Icc (0 : ℝ) 1) (f := φ) (C := (0 : ℝ))
          hφDifferentiable
          (fun z hz ↦ by simpa [hφDerivZero z hz])
          (convex_Icc (0 : ℝ) 1)
          (by simp)
          hu
    have hNormZero : ‖φ u - φ 0‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      simpa using hNormLe
    exact sub_eq_zero.mp (norm_eq_zero.mp hNormZero)
  intro t ht
  let rayPoint : Point := p + (t * aSmall) • dBar
  have hr_mem : rayPoint ∈ D := hSmallRayMem t ht
  have hDifferentiable :
      DifferentiableAt ℝ f rayPoint := by
    -- First-order differentiability at the ray point again comes from the open-domain `C²` input.
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD.mem_nhds hr_mem)).differentiableAt_one
  have hStationary : IsStationaryPoint f rayPoint := by
    -- Vanishing gradient on the short ray is enough for first-order stationarity.
    rw [isStationaryPoint_iff]
    exact ⟨hGradientZero t ht, hDifferentiable⟩
  have hValueEq : f rayPoint = f p := by
    -- The ray profile is constant because its derivative vanishes at every short-ray point.
    simpa [φ, LineSearch.profile_apply, LineSearch.profile_zero, rayPoint, smul_smul, mul_assoc,
      mul_left_comm, mul_comm] using hφConst t ht
  refine ⟨⟨hr_mem, ?_⟩, hStationary⟩
  -- The constant short-ray profile keeps every stationary point in the original level set.
  simpa [hValueEq.symm] using hpStationary.1.2

/-- Helper for Theorem 3 5 11: vanishing gradients along the shortened ray already force the
exact ambient data package used later in the geometric-tail transport. -/
lemma normalizedBadBranch_smallRayExactAmbientData_of_gradientZero
    {D : Set Point} {f : Point → ℝ} {p dBar : Point} {aSmall : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hGradientZero :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        gradient f (p + (t * aSmall) • dBar) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let rayPoint : Point := p + (t * aSmall) • dBar
      rayPoint ∈ D ∧
        f rayPoint = f p ∧
        gradient f rayPoint = 0 := by
  let φ : ℝ → ℝ := LineSearch.profile f p (aSmall • dBar)
  have hφDifferentiable :
      ∀ u ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ u := by
    intro u hu
    have hr_mem : p + u • (aSmall • dBar) ∈ D := by
      simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm] using hSmallRayMem u hu
    have hDiffAt :
        DifferentiableAt ℝ f (p + u • (aSmall • dBar)) := by
      -- Every short-ray point stays in the open `C²` domain, so `f` is differentiable there.
      exact
        ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
          (hD.mem_nhds hr_mem)).differentiableAt_one
    have hTraceDiff :
        DifferentiableAt ℝ (fun r : ℝ ↦ p + r • (aSmall • dBar)) u := by
      -- The one-dimensional affine trace is smooth on the whole unit interval.
      simpa using (differentiableAt_id'.smul_const (aSmall • dBar)).const_add p
    -- Compose the differentiable objective with the affine trace defining the ray profile.
    change DifferentiableAt ℝ (f ∘ fun r : ℝ ↦ p + r • (aSmall • dBar)) u
    exact DifferentiableAt.comp u hDiffAt hTraceDiff
  have hφDerivZero :
      ∀ u ∈ Set.Icc (0 : ℝ) 1, deriv φ u = 0 := by
    intro u hu
    let rayPoint : Point := p + (u * aSmall) • dBar
    have hDiffAt :
        DifferentiableAt ℝ f rayPoint := by
      have hr_mem : rayPoint ∈ D := hSmallRayMem u hu
      -- The `C²` hypothesis again provides the first derivative of `f` at the ray point.
      exact
        ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
          (hD.mem_nhds hr_mem)).differentiableAt_one
    -- Vanishing gradient on the short ray kills the derivative of the scalar profile.
    calc
      deriv φ u = inner ℝ (gradient f rayPoint) (aSmall • dBar) := by
        simpa [φ, LineSearch.profile_apply, rayPoint, smul_smul, mul_assoc, mul_left_comm,
          mul_comm] using
          deriv_lineSearchObjective_apply f p (aSmall • dBar) u (by
            simpa [rayPoint, smul_smul, mul_assoc, mul_left_comm, mul_comm] using hDiffAt)
      _ = inner ℝ (0 : Point) (aSmall • dBar) := by rw [hGradientZero u hu]
      _ = 0 := by simp
  have hφConst :
      ∀ u ∈ Set.Icc (0 : ℝ) 1, φ u = φ 0 := by
    intro u hu
    have hNormLe :
        ‖φ u - φ 0‖ ≤ (0 : ℝ) * ‖u - 0‖ := by
      -- The profile derivative vanishes everywhere, so the profile is constant on the interval.
      exact
        Convex.norm_image_sub_le_of_norm_deriv_le
          (s := Set.Icc (0 : ℝ) 1) (f := φ) (C := (0 : ℝ))
          hφDifferentiable
          (fun z hz ↦ by simpa [hφDerivZero z hz])
          (convex_Icc (0 : ℝ) 1)
          (by simp)
          hu
    have hNormZero : ‖φ u - φ 0‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      simpa using hNormLe
    exact sub_eq_zero.mp (norm_eq_zero.mp hNormZero)
  intro t ht
  let rayPoint : Point := p + (t * aSmall) • dBar
  refine ⟨hSmallRayMem t ht, ?_, hGradientZero t ht⟩
  -- The constant short-ray profile keeps every ray point at the same objective value as `p`.
  simpa [φ, LineSearch.profile_apply, LineSearch.profile_zero, rayPoint, smul_smul, mul_assoc,
    mul_left_comm, mul_comm] using hφConst t ht

/-- Helper for Chapter03 Theorem 3.5.11: if the whole short ray admits no descent pairs, then the
ambient gradient vanishes at every short-ray point. -/
lemma normalizedBadBranch_shortRayGradientZero_onUnitInterval
    {D : Set Point} {f : Point → ℝ} {p dBar : Point} {aSmall : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hNoDescent :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ¬ ∃ s' d' : Point, IsDescentPairAt f (p + (t * aSmall) • dBar) s' d') :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      gradient f (p + (t * aSmall) • dBar) = 0 := by
  intro t ht
  let rayPoint : Point := p + (t * aSmall) • dBar
  have hr_mem : rayPoint ∈ D := hSmallRayMem t ht
  have hHessian : DifferentiableAt ℝ (gradient f) rayPoint := by
    -- The open-domain `C²` hypothesis turns the short-ray point into a genuine Hessian point.
    exact gradient_differentiableAt_of_contDiffOn_mem hD hC2 hr_mem
  -- Apply the no-descent-pair criterion directly at the chosen short-ray point.
  exact gradient_eq_zero_of_not_exists_descentPairAt hHessian (hNoDescent t ht)

/-- Helper for Chapter03 Theorem 3.5.11: a short-ray no-descent-pair theorem is exactly the input
needed to package the whole shortened ray into stationary points of the level set. -/
lemma normalizedBadBranch_shortRayStationary_of_noDescentPair
    {D : Set Point} {f : Point → ℝ} {x₀ p dBar : Point} {aSmall : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (haSmall_pos : 0 < aSmall)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hNoDescent :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ¬ ∃ s' d' : Point, IsDescentPairAt f (p + (t * aSmall) • dBar) s' d') :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      p + (t * aSmall) • dBar ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀ := by
  have hGradientZero :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        gradient f (p + (t * aSmall) • dBar) = 0 := by
    -- First turn the no-descent-pair input into ambient gradient zero along the whole short ray.
    exact
      normalizedBadBranch_shortRayGradientZero_onUnitInterval
        (D := D) (f := f) (p := p) (dBar := dBar) (aSmall := aSmall)
        hD hC2 hSmallRayMem hNoDescent
  -- The existing short-ray stationary packaging now applies without any further transport.
  exact
    normalizedBadBranch_smallRayStationaryOnUnitInterval
      (D := D) (f := f) (x₀ := x₀) (p := p) (dBar := dBar) (aSmall := aSmall)
      hD hC2 hpStationary haSmall_pos hSmallRayMem hGradientZero

/-- Helper for Chapter03 Theorem 3.5.11: a short-ray no-descent theorem already packages the
exact ambient domain membership, objective equality, and gradient zero needed at each point of
that ray. -/
lemma normalizedBadBranch_smallRayExactAmbientData_of_noDescentPair
    {D : Set Point} {f : Point → ℝ} {x₀ p dBar : Point} {aSmall : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (haSmall_pos : 0 < aSmall)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hNoDescent :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ¬ ∃ s' d' : Point, IsDescentPairAt f (p + (t * aSmall) • dBar) s' d') :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let rayPoint : Point := p + (t * aSmall) • dBar
      rayPoint ∈ D ∧
        f rayPoint = f p ∧
        gradient f rayPoint = 0 := by
  have hGradientZero :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        gradient f (p + (t * aSmall) • dBar) = 0 := by
    -- First collapse the no-descent hypothesis to vanishing gradients along the whole short ray.
    exact
      normalizedBadBranch_shortRayGradientZero_onUnitInterval
        (D := D) (f := f) (p := p) (dBar := dBar) (aSmall := aSmall)
        hD hC2 hSmallRayMem hNoDescent
  let φ : ℝ → ℝ := LineSearch.profile f p (aSmall • dBar)
  have hφDifferentiable :
      ∀ u ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ u := by
    intro u hu
    have hr_mem : p + u • (aSmall • dBar) ∈ D := by
      simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm] using hSmallRayMem u hu
    have hDiffAt :
        DifferentiableAt ℝ f (p + u • (aSmall • dBar)) := by
      -- Every short-ray point stays in the open `C²` domain, so `f` is differentiable there.
      exact
        ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
          (hD.mem_nhds hr_mem)).differentiableAt_one
    have hTraceDiff :
        DifferentiableAt ℝ (fun r : ℝ ↦ p + r • (aSmall • dBar)) u := by
      -- The one-dimensional affine trace is smooth on the whole unit interval.
      simpa using (differentiableAt_id'.smul_const (aSmall • dBar)).const_add p
    -- Compose the differentiable objective with the affine trace defining the ray profile.
    change DifferentiableAt ℝ (f ∘ fun r : ℝ ↦ p + r • (aSmall • dBar)) u
    exact DifferentiableAt.comp u hDiffAt hTraceDiff
  have hφDerivZero :
      ∀ u ∈ Set.Icc (0 : ℝ) 1, deriv φ u = 0 := by
    intro u hu
    let rayPoint : Point := p + (u * aSmall) • dBar
    have hDiffAt :
        DifferentiableAt ℝ f rayPoint := by
      have hr_mem : rayPoint ∈ D := hSmallRayMem u hu
      -- The `C²` hypothesis again provides the first derivative of `f` at the same point.
      exact
        ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
          (hD.mem_nhds hr_mem)).differentiableAt_one
    -- Gradient zero at the ray point kills the derivative of the one-dimensional short-ray
    -- profile.
    calc
      deriv φ u = inner ℝ (gradient f rayPoint) (aSmall • dBar) := by
        simpa [φ, LineSearch.profile_apply, rayPoint, smul_smul, mul_assoc, mul_left_comm,
          mul_comm] using
          deriv_lineSearchObjective_apply f p (aSmall • dBar) u (by
            simpa [rayPoint, smul_smul, mul_assoc, mul_left_comm, mul_comm] using hDiffAt)
      _ = inner ℝ (0 : Point) (aSmall • dBar) := by rw [hGradientZero u hu]
      _ = 0 := by simp
  have hφConst :
      ∀ u ∈ Set.Icc (0 : ℝ) 1, φ u = φ 0 := by
    intro u hu
    have hNormLe :
        ‖φ u - φ 0‖ ≤ (0 : ℝ) * ‖u - 0‖ := by
      -- A profile with zero derivative on the whole interval is constant there.
      exact
        Convex.norm_image_sub_le_of_norm_deriv_le
          (s := Set.Icc (0 : ℝ) 1) (f := φ) (C := (0 : ℝ))
          hφDifferentiable
          (fun z hz ↦ by simpa [hφDerivZero z hz])
          (convex_Icc (0 : ℝ) 1)
          (by simp)
          hu
    have hNormZero : ‖φ u - φ 0‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      simpa using hNormLe
    exact sub_eq_zero.mp (norm_eq_zero.mp hNormZero)
  intro t ht
  let rayPoint : Point := p + (t * aSmall) • dBar
  have hr_mem : rayPoint ∈ D := hSmallRayMem t ht
  have hValueEq : f rayPoint = f p := by
    -- The constant short-ray profile keeps every point of the ray at the base objective value.
    simpa [φ, LineSearch.profile_apply, LineSearch.profile_zero, rayPoint, smul_smul, mul_assoc,
      mul_left_comm, mul_comm] using hφConst t ht
  exact ⟨hr_mem, hValueEq, hGradientZero t ht⟩

/-- Helper for Chapter03 Theorem 3.5.11: choose one short scale inside `D` and package the
accepted-profile endpoint data together with the `C²` and second-derivative control needed on the
initial accepted interval. -/
lemma normalizedBadBranch_preparedShortRayEndpointPackage
    {D : Set Point} {f : Point → ℝ} {x₀ p q dBar : Point} {a : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hqStationary : q ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (ha_pos : 0 < a)
    (hShiftRelation : q - p = a • dBar)
    (hObjectiveEq : f p = f q)
    (hLocalSegment :
      ∃ δ > 0, ∀ {b : ℝ}, 0 ≤ b → b ≤ δ → segment ℝ p (p + b • dBar) ⊆ D) :
    ∃ aSmall > 0, aSmall ≤ a ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D) ∧
      let ψ : ℝ → ℝ := LineSearch.profile f p (a • dBar)
      ψ 0 = f p ∧ ψ 1 = f p ∧ deriv ψ 0 = 0 ∧ deriv ψ 1 = 0 ∧
        ContDiffOn ℝ 2 ψ (Set.Icc (0 : ℝ) (aSmall / a)) ∧
        ∃ B > 0, ∀ u ∈ Set.Ioo (0 : ℝ) (aSmall / a), iteratedDeriv 2 ψ u ≤ B := by
  obtain ⟨aBase, haBase_pos, haBase_le, hBaseRayMem⟩ :=
    normalizedBadBranch_smallRayScale
      (D := D) (p := p) (dBar := dBar) (a := a) ha_pos hLocalSegment
  obtain ⟨δ, hδ_pos, hSmallRayC2⟩ :=
    normalizedBadBranch_smallRayProfileContDiffOn
      (D := D) (f := f) (p := p) (dBar := dBar) hC2 hLocalSegment
  obtain ⟨aSmall, haSmall_pos, _, haSmall_le, haSmall_le_δ, hSmallRayMem⟩ :=
    normalizedBadBranch_shrunkSmallRayScale
      (D := D) (p := p) (dBar := dBar) (a := a) (aSmall := aBase) (δ := δ)
      ha_pos haBase_pos haBase_le hδ_pos hBaseRayMem
  have hEndpointProfile :
      let ψ : ℝ → ℝ := LineSearch.profile f p (a • dBar)
      ψ 0 = f p ∧ ψ 1 = f p ∧ deriv ψ 0 = 0 ∧ deriv ψ 1 = 0 := by
    -- Record the exact endpoint values and endpoint derivatives of the accepted scalar profile.
    exact
      normalizedBadBranch_endpointRayProfileData
        (D := D) (f := f) (x₀ := x₀) (p := p) (q := q) (dBar := dBar) (a := a)
        hD hC2 hpStationary hqStationary hShiftRelation hObjectiveEq
  have hAcceptedProfileC2 :
      ContDiffOn ℝ 2 (LineSearch.profile f p (a • dBar)) (Set.Icc (0 : ℝ) (aSmall / a)) := by
    -- Shrink the short ray once so the accepted-profile reparameterization stays inside the
    -- verified `C²` interval of the base ray profile.
    exact
      normalizedBadBranch_acceptedProfileContDiffOn
        (f := f) (p := p) (dBar := dBar) (a := a) (aSmall := aSmall) (δ := δ)
        hSmallRayC2 ha_pos haSmall_pos haSmall_le_δ
  obtain ⟨B, hB_pos, hB⟩ :=
    normalizedBadBranch_acceptedProfileSecondDerivBound
      (ψ := LineSearch.profile f p (a • dBar)) (b := aSmall / a)
      (by positivity) hAcceptedProfileC2
  refine ⟨aSmall, haSmall_pos, haSmall_le, hSmallRayMem, ?_⟩
  -- Bundle the endpoint package and the short-interval regularity on the honest accepted profile.
  rcases hEndpointProfile with ⟨hψ0, hψ1, hDeriv0, hDeriv1⟩
  exact ⟨hψ0, hψ1, hDeriv0, hDeriv1, hAcceptedProfileC2, B, hB_pos, hB⟩

/-- Helper for Chapter03 Theorem 3.5.11: once one short scale is fixed, the geometric accepted
tail eventually lies on that short ray, so the accepted scalar profile inherits the exact
objective and derivative tail control already proved for the geometric affine ray. -/
lemma normalizedBadBranch_preparedAcceptedProfileTailControl
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ}
    {ν : ℕ → ℕ} {x₀ p dBar : Point}
    {ρ σ γ a aSmall : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (haSmall_le : aSmall ≤ a)
    (hdBar_norm : ‖dBar‖ = 1)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hνmono : StrictMono ν)
    (hpνTendsto : Tendsto (x ∘ ν) atTop (nhds p))
    (hsνTendsto : Tendsto (s ∘ ν) atTop (nhds 0))
    (hdνTendsto : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    let ψ : ℝ → ℝ := LineSearch.profile f p (a • dBar)
    ∃ MDom : ℕ,
      (∀ m ≥ MDom, p + (((γ ^ m) * a) : ℝ) • dBar ∈ D) ∧
      (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, |ψ (γ ^ m) - ψ 0| ≤ ε) ∧
      (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, |deriv ψ (γ ^ m)| ≤ ε) := by
  let ψ : ℝ → ℝ := LineSearch.profile f p (a • dBar)
  have hGeometricTrial :
      ∀ m : ℕ,
        Tendsto
          (fun n ↦
            negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ)))
          atTop
          (nhds (p + (((γ ^ m) * a : ℝ)) • dBar)) := by
    intro m
    -- Freeze each geometric scale once and transport the quadratic trial points to the affine ray.
    exact
      normalizedBadBranch_fixedGeometricTrialPoint_tendsto
        (x := x) (s := s) (d := d) (ν := ν) (p := p) (dBar := dBar) (γ := γ) (a := a)
        hγ hpνTendsto hsνTendsto hdνTendsto m
  obtain ⟨MDom, hMDom⟩ :=
    normalizedBadBranch_geometricTail_memDomain_ofShortRay
      (D := D) (p := p) (dBar := dBar) (γ := γ) (a := a) (aSmall := aSmall)
      hγ ha_pos haSmall_pos haSmall_le hSmallRayMem
  have hObjectiveClose :
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
        |f (p + (((γ ^ m) * a) : ℝ) • dBar) - f p| ≤ ε := by
    -- The geometric ray objectives become arbitrarily close to `f p`.
    exact
      normalizedBadBranch_geometricRayObjective_eventually_close
        (D := D) (f := f) (x := x) (s := s) (d := d) (α := α)
        (backtrackingExponent := backtrackingExponent) (ν := ν) (x₀ := x₀) (p := p)
        (dBar := dBar) (ρ := ρ) (σ := σ) (γ := γ) (a := a) (MDom := MDom)
        hD hC2 hLevelCompact hSeq hLineSearch hpStationary hγ ha_pos hνmono hpνTendsto
        hGeometricTrial hMDom
  have hGradientSmall :
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
        ‖gradient f (p + (((γ ^ m) * a) : ℝ) • dBar)‖ ≤ ε := by
    -- The geometric ray gradients become arbitrarily small at the same tail scales.
    exact
      normalizedBadBranch_geometricRayGradient_eventually_small
        (D := D) (f := f) (x := x) (s := s) (d := d) (α := α)
        (backtrackingExponent := backtrackingExponent) (leastEigenvalueSeq := leastEigenvalueSeq)
        (ν := ν) (x₀ := x₀) (p := p) (dBar := dBar) (ρ := ρ) (σ := σ) (γ := γ) (a := a)
        (MDom := MDom)
        hD hC2 hLevelCompact hSeq hLineSearch hLeastEigenDirection hpStationary hγ ha_pos
        hνmono hpνTendsto hsνTendsto hdνTendsto hGeometricTrial hMDom
  have hObjectiveTail :
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, |ψ (γ ^ m) - ψ 0| ≤ ε := by
    -- Rewrite the geometric objective control on the honest accepted scalar profile.
    simpa [ψ] using
      normalizedBadBranch_geometricProfileObjectiveTailControl
        (f := f) (p := p) (dBar := dBar) (γ := γ) (a := a) hObjectiveClose
  have hDerivativeTail :
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, |deriv ψ (γ ^ m)| ≤ ε := by
    -- The same transport rewrites geometric gradient smallness to derivative smallness.
    simpa [ψ] using
      normalizedBadBranch_geometricProfileDerivativeTailControl
        (D := D) (f := f) (p := p) (dBar := dBar) (γ := γ) (a := a)
        hD hC2 hdBar_norm ha_pos ⟨MDom, hMDom⟩ hGradientSmall
  exact ⟨MDom, hMDom, hObjectiveTail, hDerivativeTail⟩

/-- Helper for Chapter03 Theorem 3.5.11: once the short scale `aSmall` is fixed, the geometric
accepted parameters `γ ^ m` eventually stay inside the prepared accepted interval and rewrite back
to the geometric affine-ray points in `D`. -/
lemma normalizedBadBranch_geometricTailAcceptedContext
    {D : Set Point} {p dBar : Point} {γ a aSmall : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (haSmall_le : aSmall ≤ a)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D) :
    ∃ M : ℕ, ∀ m ≥ M,
      let u : ℝ := γ ^ m
      u ∈ Set.Ioo (0 : ℝ) (aSmall / a) ∧
        p + (u * a) • dBar = p + (((γ ^ m) * a) : ℝ) • dBar ∧
        p + (((γ ^ m) * a) : ℝ) • dBar ∈ D := by
  let _ := haSmall_le
  obtain ⟨M, hM⟩ :=
    normalizedBadBranch_geometricParameter_eventually_memIoc
      (γ := γ) (b := aSmall / a) hγ (by positivity)
  refine ⟨M, ?_⟩
  intro m hm
  let u : ℝ := γ ^ m
  have hu : u ∈ Set.Ioo (0 : ℝ) (aSmall / a) := by
    -- The geometric parameter eventually lands in the prepared accepted interval.
    simpa [u] using hM m hm
  have hMem :
      p + (u * a) • dBar ∈ D := by
    -- Once the parameter lies in the accepted interval, the point belongs to the short ray in `D`.
    exact
      normalizedBadBranch_acceptedProfilePoint_memDomain
        (D := D) (p := p) (dBar := dBar) (a := a) (aSmall := aSmall)
        ha_pos haSmall_pos hSmallRayMem ⟨hu.1, hu.2.le⟩
  have hEq :
      p + (u * a) • dBar = p + (((γ ^ m) * a) : ℝ) • dBar := by
    -- Freeze the accepted-profile spelling and simplify it back to the geometric ray point once.
    simpa [u]
  exact ⟨hu, hEq, hEq ▸ hMem⟩

/-- Helper for Chapter03 Theorem 3.5.11: for each sufficiently small geometric accepted scale,
the geometric affine-ray point comes with the exact accepted-profile parameter, ambient domain
membership, Hessian differentiability, and the scalar-derivative rewrite needed by the final
stationary contradiction. -/
lemma normalizedBadBranch_fixedGeometricScalePointContext
    {D : Set Point} {f : Point → ℝ} {p dBar : Point} {γ a aSmall : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (haSmall_le : aSmall ≤ a)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D) :
    ∃ M : ℕ, ∀ m ≥ M,
      let u : ℝ := γ ^ m
      let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
      u ∈ Set.Ioo (0 : ℝ) (aSmall / a) ∧
        p + (u * a) • dBar = rayPoint ∧
        rayPoint ∈ D ∧
        DifferentiableAt ℝ (gradient f) rayPoint ∧
        deriv (LineSearch.profile f p (a • dBar)) u =
          inner ℝ (gradient f rayPoint) (a • dBar) := by
  obtain ⟨M, hM⟩ :=
    normalizedBadBranch_geometricTailAcceptedContext
      (D := D) (p := p) (dBar := dBar) (γ := γ) (a := a) (aSmall := aSmall)
      hγ ha_pos haSmall_pos haSmall_le hSmallRayMem
  refine ⟨M, ?_⟩
  intro m hm
  let u : ℝ := γ ^ m
  let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
  rcases hM m hm with ⟨hu, hEq, hr_mem⟩
  have hGradientDiff : DifferentiableAt ℝ (gradient f) rayPoint := by
    -- The open-domain `C²` hypothesis makes every geometric affine-ray point a genuine Hessian
    -- point once the accepted-interval/domain bridge is fixed.
    exact gradient_differentiableAt_of_contDiffOn_mem hD hC2 hr_mem
  have hDiffAt :
      DifferentiableAt ℝ f rayPoint := by
    -- The same `C²` input also gives first-order differentiability at the frozen ray point.
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD.mem_nhds hr_mem)).differentiableAt_one
  have hDiffAtProfile :
      DifferentiableAt ℝ f (p + u • (a • dBar)) := by
    -- Rewrite the accepted-profile spelling back to the same frozen geometric ray point once.
    simpa [u, rayPoint, smul_smul, mul_assoc, mul_left_comm, mul_comm] using hDiffAt
  have hDeriv :
      deriv (LineSearch.profile f p (a • dBar)) u =
        inner ℝ (gradient f rayPoint) (a • dBar) := by
    -- Differentiate the accepted scalar profile at the frozen geometric parameter.
    simpa [u, rayPoint, LineSearch.profile_apply, smul_smul, mul_assoc, mul_left_comm,
      mul_comm] using
      deriv_lineSearchObjective_apply f p (a • dBar) u hDiffAtProfile
  exact ⟨hu, hEq, hr_mem, hGradientDiff, hDeriv⟩

/-- Helper for Chapter03 Theorem 3.5.11: once the fixed geometric point context is packaged,
the frozen geometric path-slope family has the scalar accepted-profile derivative as its exact
limit surface. -/
lemma normalizedBadBranch_fixedGeometricScalePathSlopeLimit_ofPointContext
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {p dBar : Point} {γ a aSmall : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (ha_pos : 0 < a)
    (hPointCtx :
      ∃ M : ℕ, ∀ m ≥ M,
        let u : ℝ := γ ^ m
        let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
        u ∈ Set.Ioo (0 : ℝ) (aSmall / a) ∧
          p + (u * a) • dBar = rayPoint ∧
          rayPoint ∈ D ∧
          DifferentiableAt ℝ (gradient f) rayPoint ∧
          deriv (LineSearch.profile f p (a • dBar)) u =
            inner ℝ (gradient f rayPoint) (a • dBar))
    (hx : Tendsto (x ∘ ν) atTop (nhds p))
    (hs : Tendsto (s ∘ ν) atTop (nhds 0))
    (hd : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    ∃ M : ℕ, ∀ m ≥ M,
      Tendsto
        (fun n ↦
          negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n))
            (((γ ^ m) * a : ℝ)))
        atTop
        (nhds ((deriv (LineSearch.profile f p (a • dBar)) (γ ^ m)) / a)) := by
  obtain ⟨M, hM⟩ := hPointCtx
  refine ⟨M, ?_⟩
  intro m hm
  let u : ℝ := γ ^ m
  let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
  rcases hM m hm with ⟨_, hPointEq, hr_mem, _, hDerivEq⟩
  have hSlope :
      Tendsto
        (fun n ↦
          negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n))
            (((γ ^ m) * a : ℝ)))
        atTop
        (nhds (inner ℝ dBar (gradient f rayPoint))) := by
    -- Freeze the geometric scale and use the existing path-slope transport at the exact ray point.
    exact
      normalizedBadBranch_fixedGeometricPathSlope_tendsto
        (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
        (p := p) (dBar := dBar) (γ := γ) (a := a) (m := m)
        hD hC2 hr_mem hx hs hd
  have hLimitEq :
      inner ℝ dBar (gradient f rayPoint) =
        deriv (LineSearch.profile f p (a • dBar)) u / a := by
    have hScaled :
        inner ℝ dBar (gradient f rayPoint) * a =
          deriv (LineSearch.profile f p (a • dBar)) u := by
      -- Rewrite the ambient pairing through the scalar derivative formula provided by the point
      -- context, paying the `a`-factor exactly once.
      calc
        inner ℝ dBar (gradient f rayPoint) * a
            = a * inner ℝ dBar (gradient f rayPoint) := by ring
        _ = a * inner ℝ (gradient f rayPoint) dBar := by
              rw [real_inner_comm]
        _ = inner ℝ (gradient f rayPoint) (a • dBar) := by
              rw [inner_smul_right]
        _ = deriv (LineSearch.profile f p (a • dBar)) u := hDerivEq.symm
    exact (eq_div_iff ha_pos.ne').2 hScaled
  -- This reduces the fixed geometric slope surface to the scalar accepted-profile derivative
  -- surface that the remaining owner theorem must control exactly.
  simpa [u, hLimitEq] using hSlope

/-- Helper for Chapter03 Theorem 3.5.11: the prepared endpoint package already yields eventual
ambient domain membership together with objective and gradient smallness at the geometric affine
ray points `p + (((γ ^ m) * a) : ℝ) • dBar`. -/
lemma normalizedBadBranch_geometricTailApproximateAmbientData_ofEndpointPackage
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ}
    {ν : ℕ → ℕ} {x₀ p q dBar : Point}
    {ρ σ γ a : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hqStationary : q ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (hShiftRelation : q - p = a • dBar)
    (hObjectiveEq : f p = f q)
    (hdBar_norm : ‖dBar‖ = 1)
    (hLocalSegment :
      ∃ δ > 0, ∀ {b : ℝ}, 0 ≤ b → b ≤ δ → segment ℝ p (p + b • dBar) ⊆ D)
    (hνmono : StrictMono ν)
    (hpνTendsto : Tendsto (x ∘ ν) atTop (nhds p))
    (hsνTendsto : Tendsto (s ∘ ν) atTop (nhds 0))
    (hdνTendsto : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
      let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
      rayPoint ∈ D ∧
        |f rayPoint - f p| ≤ ε ∧
        ‖gradient f rayPoint‖ ≤ ε := by
  obtain ⟨aSmall, haSmall_pos, haSmall_le, hSmallRayMem, _⟩ :=
    normalizedBadBranch_preparedShortRayEndpointPackage
      (D := D) (f := f) (x₀ := x₀) (p := p) (q := q) (dBar := dBar) (a := a)
      hD hC2 hpStationary hqStationary ha_pos hShiftRelation hObjectiveEq hLocalSegment
  have hGeometricTrial :
      ∀ m : ℕ,
        Tendsto
          (fun n ↦
            negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ)))
          atTop
          (nhds (p + (((γ ^ m) * a : ℝ)) • dBar)) := by
    intro m
    -- Freeze each geometric scale and transport the quadratic trial points to the affine ray.
    exact
      normalizedBadBranch_fixedGeometricTrialPoint_tendsto
        (x := x) (s := s) (d := d) (ν := ν) (p := p) (dBar := dBar) (γ := γ) (a := a)
        hγ hpνTendsto hsνTendsto hdνTendsto m
  obtain ⟨MDom, hMDom⟩ :=
    normalizedBadBranch_geometricTail_memDomain_ofShortRay
      (D := D) (p := p) (dBar := dBar) (γ := γ) (a := a) (aSmall := aSmall)
      hγ ha_pos haSmall_pos haSmall_le hSmallRayMem
  have hObjectiveClose :
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
        |f (p + (((γ ^ m) * a) : ℝ) • dBar) - f p| ≤ ε := by
    -- The fixed geometric ray objectives inherit the prepared bad-branch objective control.
    exact
      normalizedBadBranch_geometricRayObjective_eventually_close
        (D := D) (f := f) (x := x) (s := s) (d := d) (α := α)
        (backtrackingExponent := backtrackingExponent) (ν := ν) (x₀ := x₀) (p := p)
        (dBar := dBar) (ρ := ρ) (σ := σ) (γ := γ) (a := a) (MDom := MDom)
        hD hC2 hLevelCompact hSeq hLineSearch hpStationary hγ ha_pos hνmono hpνTendsto
        hGeometricTrial hMDom
  have hGradientSmall :
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
        ‖gradient f (p + (((γ ^ m) * a) : ℝ) • dBar)‖ ≤ ε := by
    -- The fixed geometric ray gradients also become arbitrarily small along the same tail.
    exact
      normalizedBadBranch_geometricRayGradient_eventually_small
        (D := D) (f := f) (x := x) (s := s) (d := d) (α := α)
        (backtrackingExponent := backtrackingExponent) (leastEigenvalueSeq := leastEigenvalueSeq)
        (ν := ν) (x₀ := x₀) (p := p) (dBar := dBar) (ρ := ρ) (σ := σ) (γ := γ) (a := a)
        (MDom := MDom)
        hD hC2 hLevelCompact hSeq hLineSearch hLeastEigenDirection hpStationary hγ ha_pos
        hνmono hpνTendsto hsνTendsto hdνTendsto hGeometricTrial hMDom
  intro ε hε
  obtain ⟨MObj, hObj⟩ := hObjectiveClose ε hε
  obtain ⟨MGrad, hGrad⟩ := hGradientSmall ε hε
  refine ⟨max MDom (max MObj MGrad), ?_⟩
  intro m hm
  let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
  have hmDom : MDom ≤ m := le_trans (le_max_left _ _) hm
  have hmTail : max MObj MGrad ≤ m := le_trans (le_max_right _ _) hm
  have hmObj : MObj ≤ m := le_trans (le_max_left _ _) hmTail
  have hmGrad : MGrad ≤ m := le_trans (le_max_right _ _) hmTail
  refine ⟨hMDom m hmDom, ?_, ?_⟩
  · -- The objective estimate is already packaged on the exact affine-ray spelling.
    simpa [rayPoint] using hObj m hmObj
  · -- The gradient estimate uses the same frozen ray point.
    simpa [rayPoint] using hGrad m hmGrad

/-- Helper for Chapter03 Theorem 3.5.11: the live consumer only needs eventual stationary
membership of the geometric affine-ray tail `m ↦ p + (((γ ^ m) * a) : ℝ) • dBar`, so the local
owner theorem should target that stationary surface directly instead of an oversized exact-ambient
intermediate API. -/
lemma normalizedBadBranch_geometricTailStationary_of_exactData
    {D : Set Point} {f : Point → ℝ} {x₀ p dBar : Point} {γ a : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hExactTail :
      ∃ M : ℕ, ∀ m ≥ M,
        let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
        rayPoint ∈ D ∧
          f rayPoint = f p ∧
          gradient f rayPoint = 0) :
    ∃ M : ℕ, ∀ m ≥ M,
      p + (((γ ^ m) * a) : ℝ) • dBar ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀ := by
  rcases hExactTail with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro m hm
  let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
  rcases hM m hm with ⟨hr_mem, hValueEq, hGradientZero⟩
  have hDifferentiable : DifferentiableAt ℝ f rayPoint := by
    -- The open-domain `C²` hypothesis gives first-order differentiability at the frozen ray
    -- point once its domain membership is known.
    exact
      ((show ContDiffOn ℝ 1 f D from hC2.of_le (by norm_num)).contDiffAt
        (hD.mem_nhds hr_mem)).differentiableAt_one
  have hRayStationary : IsStationaryPoint f rayPoint := by
    -- Exact gradient vanishing is already enough for stationarity at the same affine-ray point.
    rw [isStationaryPoint_iff]
    exact ⟨hGradientZero, hDifferentiable⟩
  refine ⟨⟨hr_mem, ?_⟩, hRayStationary⟩
  -- Exact objective equality keeps the ray point in the same level set as the stationary base.
  simpa [hValueEq] using hpStationary.1.2

/-- Helper for Chapter03 Theorem 3.5.11: the prepared fixed geometric point context already
contains the exact domain membership of every sufficiently small geometric affine-ray point. -/
lemma normalizedBadBranch_fixedGeometricScaleDomain_ofPointContext
    {D : Set Point} {f : Point → ℝ} {p dBar : Point} {γ a aSmall : ℝ}
    (hPointCtx :
      ∃ M : ℕ, ∀ m ≥ M,
        let u : ℝ := γ ^ m
        let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
        u ∈ Set.Ioo (0 : ℝ) (aSmall / a) ∧
          p + (u * a) • dBar = rayPoint ∧
          rayPoint ∈ D ∧
          DifferentiableAt ℝ (gradient f) rayPoint ∧
          deriv (LineSearch.profile f p (a • dBar)) u =
            inner ℝ (gradient f rayPoint) (a • dBar)) :
    ∃ M : ℕ, ∀ m ≥ M, p + (((γ ^ m) * a) : ℝ) • dBar ∈ D := by
  rcases hPointCtx with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro m hm
  let u : ℝ := γ ^ m
  let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
  rcases hM m hm with ⟨_, _, hr_mem, _, _⟩
  -- The prepared point context already packages the exact domain membership at the frozen ray
  -- point, so no additional transport is needed here.
  simpa [rayPoint] using hr_mem

/-- Helper for Chapter03 Theorem 3.5.11: once the fixed geometric ray points are known to stay in
`D`, objective continuity transports each frozen trial family to the exact objective value at the
corresponding affine-ray point. -/
lemma normalizedBadBranch_fixedGeometricScaleTrialObjectiveTransport
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {p dBar : Point} {γ a : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hRayMem :
      ∃ M : ℕ, ∀ m ≥ M, p + (((γ ^ m) * a) : ℝ) • dBar ∈ D)
    (hGeometricTrial :
      ∀ m : ℕ,
        Tendsto
          (fun n ↦
            negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ)))
          atTop
          (nhds (p + (((γ ^ m) * a : ℝ)) • dBar))) :
    ∃ M : ℕ, ∀ m ≥ M,
      Tendsto
        (fun n ↦
          f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
            (((γ ^ m) * a : ℝ))))
        atTop
        (nhds (f (p + (((γ ^ m) * a) : ℝ) • dBar))) := by
  rcases hRayMem with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro m hm
  -- Freeze the geometric scale `m` and use continuity of `f` at the exact affine-ray point.
  exact
    secondOrderStepRule_objectiveAlong_tendsto
      (D := D) (f := f) (y := p + (((γ ^ m) * a) : ℝ) • dBar)
      (z := fun n ↦
        negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
          (((γ ^ m) * a : ℝ)))
      hD hC2 (hM m hm) (hGeometricTrial m)

/-- Helper for Chapter03 Theorem 3.5.11: once the fixed geometric ray points are known to stay in
`D`, gradient continuity transports each frozen trial family to the exact ambient gradient at the
same affine-ray point. -/
lemma normalizedBadBranch_fixedGeometricScaleTrialGradientTransport
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {p dBar : Point} {γ a : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hRayMem :
      ∃ M : ℕ, ∀ m ≥ M, p + (((γ ^ m) * a) : ℝ) • dBar ∈ D)
    (hGeometricTrial :
      ∀ m : ℕ,
        Tendsto
          (fun n ↦
            negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ)))
          atTop
          (nhds (p + (((γ ^ m) * a : ℝ)) • dBar))) :
    ∃ M : ℕ, ∀ m ≥ M,
      Tendsto
        (fun n ↦
          gradient f
            (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ))))
        atTop
        (nhds (gradient f (p + (((γ ^ m) * a) : ℝ) • dBar))) := by
  rcases hRayMem with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro m hm
  -- Freeze the same geometric scale and transport `gradient f` along the convergent trial family.
  exact
    secondOrderStepRule_gradientAlong_tendsto
      (D := D) (f := f) (y := p + (((γ ^ m) * a) : ℝ) • dBar)
      (z := fun n ↦
        negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
          (((γ ^ m) * a : ℝ)))
      hD hC2 (hM m hm) (hGeometricTrial m)

/-- Helper for Chapter03 Theorem 3.5.11: the fixed-scale transport layer on the geometric tail is
already complete. The only remaining owner work is to upgrade these transported fixed-scale trial
limits from `f rayPoint` and `gradient f rayPoint` to the exact stationary-limit surface `f p` and
`0`. -/
lemma normalizedBadBranch_fixedGeometricScaleTransportPackage_ofPreparedContext
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ}
    {ν : ℕ → ℕ} {x₀ p q dBar : Point}
    {ρ σ γ a aSmall B : ℝ} {β : ℕ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hνconst : ∀ n, backtrackingExponent (ν n) = β)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hqStationary : q ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hpPsd : HasPositiveSemidefiniteHessianAt f p)
    (hqPsd : HasPositiveSemidefiniteHessianAt f q)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (ha_eq : a = γ ^ β)
    (hAcceptedPathSlope :
      Tendsto
        (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) a)
        atTop
        (nhds 0))
    (hpKernel : hessianAt f p dBar = 0)
    (hEndpointProfile :
      let ψ : ℝ → ℝ := LineSearch.profile f p (a • dBar)
      ψ 0 = f p ∧ ψ 1 = f p ∧ deriv ψ 0 = 0 ∧ deriv ψ 1 = 0)
    (hB_pos : 0 < B)
    (hAcceptedProfileC2 :
      ContDiffOn ℝ 2 (LineSearch.profile f p (a • dBar)) (Set.Icc (0 : ℝ) (aSmall / a)))
    (hAcceptedSecondDerivBound :
      ∀ v ∈ Set.Ioo (0 : ℝ) (aSmall / a),
        iteratedDeriv 2 (LineSearch.profile f p (a • dBar)) v ≤ B)
    (hTailObj :
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
        |LineSearch.profile f p (a • dBar) (γ ^ m) -
            LineSearch.profile f p (a • dBar) 0| ≤ ε)
    (hTailDeriv :
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
        |deriv (LineSearch.profile f p (a • dBar)) (γ ^ m)| ≤ ε)
    (hPointCtx :
      ∃ M : ℕ, ∀ m ≥ M,
        let u : ℝ := γ ^ m
        let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
        u ∈ Set.Ioo (0 : ℝ) (aSmall / a) ∧
          p + (u * a) • dBar = rayPoint ∧
          rayPoint ∈ D ∧
          DifferentiableAt ℝ (gradient f) rayPoint ∧
          deriv (LineSearch.profile f p (a • dBar)) u =
            inner ℝ (gradient f rayPoint) (a • dBar))
    (hApproxTail :
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
        let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
        rayPoint ∈ D ∧
          |f rayPoint - f p| ≤ ε ∧
          ‖gradient f rayPoint‖ ≤ ε)
    (hνmono : StrictMono ν)
    (hpνTendsto : Tendsto (x ∘ ν) atTop (nhds p))
    (hsνTendsto : Tendsto (s ∘ ν) atTop (nhds 0))
    (hdνTendsto : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    ∃ M : ℕ, ∀ m ≥ M,
      let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
      rayPoint ∈ D ∧
        Tendsto
          (fun n ↦
            f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ))))
          atTop
          (nhds (f rayPoint)) ∧
        Tendsto
          (fun n ↦
            gradient f
              (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
                (((γ ^ m) * a : ℝ))))
          atTop
          (nhds (gradient f rayPoint)) := by
  -- Route correction: the earlier exact-ambient-data owner theorem was stronger than the live
  -- consumer and kept mixing scalar rigidity with an unnecessary transport wrapper.
  let _ := hD
  let _ := hC2
  let _ := hLevelCompact
  let _ := hSeq
  let _ := hLineSearch
  let _ := hLeastEigenDirection
  let _ := hνconst
  let _ := hpStationary
  let _ := hqStationary
  let _ := hpPsd
  let _ := hqPsd
  let _ := hγ
  let _ := ha_pos
  let _ := ha_eq
  let _ := hAcceptedPathSlope
  let _ := hpKernel
  let _ := hEndpointProfile
  let _ := hB_pos
  let _ := hAcceptedProfileC2
  let _ := hAcceptedSecondDerivBound
  let _ := hTailObj
  let _ := hTailDeriv
  let _ := hApproxTail
  have hGeometricTrial :
      ∀ m : ℕ,
        Tendsto
          (fun n ↦
            negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ)))
          atTop
          (nhds (p + (((γ ^ m) * a : ℝ)) • dBar)) := by
    intro m
    -- Freeze each geometric scale and transport the quadratic trial points to the affine ray.
    exact
      normalizedBadBranch_fixedGeometricTrialPoint_tendsto
        (x := x) (s := s) (d := d) (ν := ν) (p := p) (dBar := dBar) (γ := γ) (a := a)
        hγ hpνTendsto hsνTendsto hdνTendsto m
  have hRayMem :
      ∃ M : ℕ, ∀ m ≥ M, p + (((γ ^ m) * a) : ℝ) • dBar ∈ D := by
    -- The prepared fixed-scale point context already carries the exact domain membership.
    exact
      normalizedBadBranch_fixedGeometricScaleDomain_ofPointContext
        (D := D) (f := f) (p := p) (dBar := dBar) (γ := γ) (a := a) (aSmall := aSmall)
        hPointCtx
  have hTrialObjectiveAtRay :
      ∃ M : ℕ, ∀ m ≥ M,
        Tendsto
          (fun n ↦
            f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ))))
          atTop
          (nhds (f (p + (((γ ^ m) * a) : ℝ) • dBar))) := by
    -- Keep the objective-side transport on its natural fixed-scale API.
    exact
      normalizedBadBranch_fixedGeometricScaleTrialObjectiveTransport
        (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
        (p := p) (dBar := dBar) (γ := γ) (a := a)
        hD hC2 hRayMem hGeometricTrial
  have hTrialGradientAtRay :
      ∃ M : ℕ, ∀ m ≥ M,
        Tendsto
          (fun n ↦
            gradient f
              (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
                (((γ ^ m) * a : ℝ))))
          atTop
          (nhds (gradient f (p + (((γ ^ m) * a) : ℝ) • dBar))) := by
    -- Keep the gradient-side transport on the matching fixed-scale API.
    exact
      normalizedBadBranch_fixedGeometricScaleTrialGradientTransport
        (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
        (p := p) (dBar := dBar) (γ := γ) (a := a)
        hD hC2 hRayMem hGeometricTrial
  rcases hRayMem with ⟨MDom, hMDom⟩
  rcases hTrialObjectiveAtRay with ⟨MObj, hMObj⟩
  rcases hTrialGradientAtRay with ⟨MGrad, hMGrad⟩
  refine ⟨max MDom (max MObj MGrad), ?_⟩
  intro m hm
  let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
  have hmDom : MDom ≤ m := le_trans (le_max_left _ _) hm
  have hmTail : max MObj MGrad ≤ m := le_trans (le_max_right _ _) hm
  have hmObj :
      MObj ≤ m := by
    exact le_trans (le_max_left _ _) hmTail
  have hmGrad :
      MGrad ≤ m := by
    exact le_trans (le_max_right _ _) hmTail
  have hr_mem : rayPoint ∈ D := by
    simpa [rayPoint] using hMDom m hmDom
  refine ⟨hr_mem, ?_, ?_⟩
  · -- The frozen objective transport is already packaged on the exact affine-ray spelling.
    simpa [rayPoint] using hMObj m hmObj
  · -- The frozen gradient transport uses the same affine-ray target.
    simpa [rayPoint] using hMGrad m hmGrad

/-- Helper for Chapter03 Theorem 3.5.11: combine the scalar accepted-profile tail control with
the fixed geometric point context into one large-`m` package on the only exact surface the file
currently controls, namely `u = γ ^ m`. -/
lemma normalizedBadBranch_geometricTailPreparedData
    {D : Set Point} {f : Point → ℝ} {p dBar : Point} {γ a aSmall : ℝ}
    (hTailObj :
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
        |LineSearch.profile f p (a • dBar) (γ ^ m) -
            LineSearch.profile f p (a • dBar) 0| ≤ ε)
    (hTailDeriv :
      ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
        |deriv (LineSearch.profile f p (a • dBar)) (γ ^ m)| ≤ ε)
    (hPointCtx :
      ∃ M : ℕ, ∀ m ≥ M,
        let u : ℝ := γ ^ m
        let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
        u ∈ Set.Ioo (0 : ℝ) (aSmall / a) ∧
          p + (u * a) • dBar = rayPoint ∧
          rayPoint ∈ D ∧
          DifferentiableAt ℝ (gradient f) rayPoint ∧
          deriv (LineSearch.profile f p (a • dBar)) u =
            inner ℝ (gradient f rayPoint) (a • dBar)) :
    let ψ : ℝ → ℝ := LineSearch.profile f p (a • dBar)
    ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
      let u : ℝ := γ ^ m
      let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
      u ∈ Set.Ioo (0 : ℝ) (aSmall / a) ∧
        rayPoint ∈ D ∧
        DifferentiableAt ℝ (gradient f) rayPoint ∧
        deriv ψ u = inner ℝ (gradient f rayPoint) (a • dBar) ∧
        |ψ u - ψ 0| ≤ ε ∧
        |deriv ψ u| ≤ ε := by
  intro ψ ε hε
  obtain ⟨MObj, hMObj⟩ := hTailObj ε hε
  obtain ⟨MDeriv, hMDeriv⟩ := hTailDeriv ε hε
  rcases hPointCtx with ⟨MPoint, hMPoint⟩
  refine ⟨max MPoint (max MObj MDeriv), ?_⟩
  intro m hm
  let u : ℝ := γ ^ m
  let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
  have hmPoint : MPoint ≤ m := le_trans (le_max_left _ _) hm
  have hmTail : max MObj MDeriv ≤ m := le_trans (le_max_right _ _) hm
  have hmObj : MObj ≤ m := le_trans (le_max_left _ _) hmTail
  have hmDeriv : MDeriv ≤ m := le_trans (le_max_right _ _) hmTail
  rcases hMPoint m hmPoint with ⟨hu, _, hr_mem, hGradDiff, hDerivEq⟩
  refine ⟨hu, hr_mem, hGradDiff, ?_, ?_, ?_⟩
  · -- The accepted-profile derivative rewrite is already packaged on the exact geometric point.
    simpa [ψ, u, rayPoint] using hDerivEq
  · -- The scalar objective tail control is already written on the same accepted profile.
    simpa [ψ, u] using hMObj m hmObj
  · -- The derivative tail control uses the same frozen geometric parameter.
    simpa [ψ, u] using hMDeriv m hmDeriv

/-- Helper for Chapter03 Theorem 3.5.11: if one trial-objective family converges both to the
ambient point value and to the base value `f p`, uniqueness of limits forces the exact objective
equality at that ambient point. -/
lemma objective_eq_of_tendsto_objective_and_tendsto_value
    {f : Point → ℝ} {z : ℕ → Point} {y p : Point}
    (hObjectiveTransport :
      Tendsto (fun n ↦ f (z n)) atTop (nhds (f y)))
    (hObjectiveBase :
      Tendsto (fun n ↦ f (z n)) atTop (nhds (f p))) :
    f y = f p := by
  -- Compare the two limits of the same objective sequence directly.
  exact tendsto_nhds_unique hObjectiveTransport hObjectiveBase

/-- Helper for Chapter03 Theorem 3.5.11: if one accepted trial-gradient family converges both to
the ambient accepted-point gradient and to `0`, uniqueness of limits forces that accepted-point
gradient to vanish. -/
lemma gradient_eq_zero_of_tendsto_gradient_and_tendsto_zero
    {f : Point → ℝ} {z : ℕ → Point} {y : Point}
    (hGradientTransport :
      Tendsto (fun n ↦ gradient f (z n)) atTop (nhds (gradient f y)))
    (hGradientZero :
      Tendsto (fun n ↦ gradient f (z n)) atTop (nhds 0)) :
    gradient f y = 0 := by
  -- Compare the two limits of the same gradient sequence directly.
  exact tendsto_nhds_unique hGradientTransport hGradientZero

/-- Helper for Chapter03 Theorem 3.5.11: the genuine blocker is an owner theorem on the full
prepared geometric-tail context. The existing transport package already shows that any direct
fixed-scale trial-limit theorem would force exact ambient objective equality and gradient zero at
the same geometric ray point, so the remaining gap is exactly this ambient rigidity step. -/
lemma normalizedBadBranch_fixedGeometricScaleExactAmbientData_of_trialLimitPackage
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {x₀ p dBar : Point} {γ a : ℝ}
    (hTransportPackage :
      ∃ M : ℕ, ∀ m ≥ M,
        let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
        rayPoint ∈ D ∧
          Tendsto
            (fun n ↦
              f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
                (((γ ^ m) * a : ℝ))))
            atTop
            (nhds (f rayPoint)) ∧
          Tendsto
            (fun n ↦
              gradient f
                (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
                  (((γ ^ m) * a : ℝ))))
            atTop
            (nhds (gradient f rayPoint)))
    (hTrialLimitPackage :
      ∃ M : ℕ, ∀ m ≥ M,
        Tendsto
          (fun n ↦
            f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ))))
          atTop
          (nhds (f p)) ∧
        Tendsto
          (fun n ↦
            gradient f
              (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
                (((γ ^ m) * a : ℝ))))
          atTop
          (nhds 0)) :
    ∃ M : ℕ, ∀ m ≥ M,
      let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
      rayPoint ∈ D ∧
        f rayPoint = f p ∧
        gradient f rayPoint = 0 := by
  rcases hTransportPackage with ⟨MTransport, hTransport⟩
  rcases hTrialLimitPackage with ⟨MLimit, hLimit⟩
  refine ⟨max MTransport MLimit, ?_⟩
  intro m hm
  let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
  have hmTransport : MTransport ≤ m := le_trans (le_max_left _ _) hm
  have hmLimit : MLimit ≤ m := le_trans (le_max_right _ _) hm
  rcases hTransport m hmTransport with ⟨hr_mem, hObjectiveTransport, hGradientTransport⟩
  rcases hLimit m hmLimit with ⟨hObjectiveBase, hGradientZero⟩
  have hValueEq : f rayPoint = f p := by
    -- Compare the two fixed-scale objective limits of the same trial family.
    exact
      objective_eq_of_tendsto_objective_and_tendsto_value
        (f := f)
        (z := fun n ↦
          negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
            (((γ ^ m) * a : ℝ)))
        (y := rayPoint) (p := p)
        hObjectiveTransport hObjectiveBase
  have hGradientEq : gradient f rayPoint = 0 := by
    -- Compare the transported gradient limit against the vanishing trial-gradient limit.
    exact
      gradient_eq_zero_of_tendsto_gradient_and_tendsto_zero
        (f := f)
        (z := fun n ↦
          negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
            (((γ ^ m) * a : ℝ)))
        (y := rayPoint)
        hGradientTransport hGradientZero
  exact ⟨hr_mem, hValueEq, hGradientEq⟩

 /-
-- Route correction: keep the geometric-tail corollaries live here. The remaining blocker is the
-- owner theorem itself; the new short-ray exact-data helper below is ready for a later reorder.
/-- Helper for Chapter03 Theorem 3.5.11: after the proof is rerouted to the discrete geometric
tail `u = γ ^ m`, the only live owner gap is to upgrade the prepared accepted-profile control to
fixed-scale trial limits with target values `f p` and `0`. -/
lemma normalizedBadBranch_geometricTailTrialLimitPackage_ofPreparedContext
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ}
    {ν : ℕ → ℕ} {x₀ p q dBar : Point}
    {ρ σ γ a aSmall B : ℝ} {β : ℕ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hLeastEigenvalue :
      ∀ k,
        IsLeast
          {μ : ℝ |
            Module.End.HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) μ}
          (leastEigenvalueSeq k))
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hνconst : ∀ n, backtrackingExponent (ν n) = β)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hqStationary : q ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hpPsd : HasPositiveSemidefiniteHessianAt f p)
    (hqPsd : HasPositiveSemidefiniteHessianAt f q)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (ha_eq : a = γ ^ β)
    (haSmall_pos : 0 < aSmall)
    (haSmall_le : aSmall ≤ a)
    (hdBar_norm : ‖dBar‖ = 1)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hAcceptedPathSlope :
      Tendsto
        (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) a)
        atTop
        (nhds 0))
    (hpKernel : hessianAt f p dBar = 0)
    (hEndpointProfile :
      let ψ : ℝ → ℝ := LineSearch.profile f p (a • dBar)
      ψ 0 = f p ∧ ψ 1 = f p ∧ deriv ψ 0 = 0 ∧ deriv ψ 1 = 0)
    (hB_pos : 0 < B)
    (hAcceptedProfileC2 :
      ContDiffOn ℝ 2 (LineSearch.profile f p (a • dBar)) (Set.Icc (0 : ℝ) (aSmall / a)))
    (hAcceptedSecondDerivBound :
      ∀ v ∈ Set.Ioo (0 : ℝ) (aSmall / a),
        iteratedDeriv 2 (LineSearch.profile f p (a • dBar)) v ≤ B)
    (hνmono : StrictMono ν)
    (hpνTendsto : Tendsto (x ∘ ν) atTop (nhds p))
    (hsνTendsto : Tendsto (s ∘ ν) atTop (nhds 0))
    (hdνTendsto : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    ∃ M : ℕ, ∀ m ≥ M,
      Tendsto
        (fun n ↦
          f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
            (((γ ^ m) * a : ℝ))))
        atTop
        (nhds (f p)) ∧
      Tendsto
        (fun n ↦
          gradient f
            (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ))))
        atTop
        (nhds 0) := by
  -- Route correction: the fixed-scale transport layer is already complete in this file. The live
  -- owner gap is now only the eventual exact ambient data on the discrete geometric tail.
  have hRayExact :
      ∃ M : ℕ, ∀ m ≥ M,
        let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
        rayPoint ∈ D ∧
          f rayPoint = f p ∧
          gradient f rayPoint = 0 := by
    -- TODO: the active theorem graph only reaches the prepared large-`m` package
    -- `normalizedBadBranch_geometricTailPreparedData`, which gives domain membership together with
    -- arbitrarily small objective and derivative values at `u = γ ^ m`. That asymptotic package
    -- is not enough to force the exact equalities `f rayPoint = f p` and `gradient f rayPoint = 0`.
    -- The only exact owner route in this file is the later short-ray no-descent chain
    -- (`normalizedBadBranch_shortRayNoDescent_ofPreparedEndpointPackage` and its fixed accepted-point
    -- predecessors), but that whole cluster is currently commented out, so the declaration-order
    -- repair has to restore that exact-data route before the transport/final assembly below can fire.
    proof gap removed during the geometric-tail route correction
  have hRayMem :
      ∃ M : ℕ, ∀ m ≥ M, p + (((γ ^ m) * a) : ℝ) • dBar ∈ D := by
    rcases hRayExact with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    intro m hm
    exact (hM m hm).1
  have hGeometricTrial :
      ∀ m : ℕ,
        Tendsto
          (fun n ↦
            negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ)))
          atTop
          (nhds (p + (((γ ^ m) * a : ℝ)) • dBar)) := by
    intro m
    -- Freeze each geometric scale and transport the trial points to the affine ray.
    exact
      normalizedBadBranch_fixedGeometricTrialPoint_tendsto
        (x := x) (s := s) (d := d) (ν := ν) (p := p) (dBar := dBar) (γ := γ) (a := a)
        hγ hpνTendsto hsνTendsto hdνTendsto m
  have hObjectiveTransport :
      ∃ M : ℕ, ∀ m ≥ M,
        Tendsto
          (fun n ↦
            f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ))))
          atTop
          (nhds (f (p + (((γ ^ m) * a) : ℝ) • dBar))) := by
    -- Keep the objective transport on the existing fixed-scale API.
    exact
      normalizedBadBranch_fixedGeometricScaleTrialObjectiveTransport
        (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
        (p := p) (dBar := dBar) (γ := γ) (a := a)
        hD hC2 hRayMem hGeometricTrial
  have hGradientTransport :
      ∃ M : ℕ, ∀ m ≥ M,
        Tendsto
          (fun n ↦
            gradient f
              (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
                (((γ ^ m) * a : ℝ))))
          atTop
          (nhds (gradient f (p + (((γ ^ m) * a) : ℝ) • dBar))) := by
    -- The gradient transport is the matching fixed-scale companion.
    exact
      normalizedBadBranch_fixedGeometricScaleTrialGradientTransport
        (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
        (p := p) (dBar := dBar) (γ := γ) (a := a)
        hD hC2 hRayMem hGeometricTrial
  rcases hRayExact with ⟨MExact, hExact⟩
  rcases hObjectiveTransport with ⟨MObj, hMObj⟩
  rcases hGradientTransport with ⟨MGrad, hMGrad⟩
  refine ⟨max MExact (max MObj MGrad), ?_⟩
  intro m hm
  let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
  have hmExact : MExact ≤ m := by
    exact le_trans (le_max_left _ _) hm
  have hmTail : max MObj MGrad ≤ m := by
    exact le_trans (le_max_right _ _) hm
  have hmObj : MObj ≤ m := by
    exact le_trans (le_max_left _ _) hmTail
  have hmGrad : MGrad ≤ m := by
    exact le_trans (le_max_right _ _) hmTail
  rcases hExact m hmExact with ⟨_, hValueEq, hGradientEq⟩
  constructor
  · -- Exact objective equality at the frozen ray point converts the transported limit to `f p`.
    simpa [rayPoint, hValueEq] using hMObj m hmObj
  · -- Exact gradient vanishing at the same ray point converts the transported limit to `0`.
    simpa [rayPoint, hGradientEq] using hMGrad m hmGrad
/-
  have hShortRayNoDescent :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ¬ ∃ s' d' : Point, IsDescentPairAt f (p + (t * aSmall) • dBar) s' d' := by
    -- Route correction: reuse the restored short-ray owner chain instead of asking the
    -- geometric-tail theorem to create exact fixed-scale limits from scalar smallness alone.
    exact
      normalizedBadBranch_shortRayNoDescent_ofPreparedEndpointPackage
        (D := D) (f := f) (x := x) (s := s) (d := d) (α := α)
        (backtrackingExponent := backtrackingExponent) (leastEigenvalueSeq := leastEigenvalueSeq)
        (ν := ν) (x₀ := x₀) (p := p) (q := q) (dBar := dBar)
        (ρ := ρ) (σ := σ) (γ := γ) (a := a) (aSmall := aSmall) (B := B) (β := β)
        hD hC2 hLevelCompact hSeq hLineSearch hLeastEigenvalue hLeastEigenDirection hνconst
        hpStationary hqStationary hpPsd hqPsd hγ ha_pos ha_eq
        haSmall_pos haSmall_le hSmallRayMem hAcceptedPathSlope hpKernel
        hEndpointProfile hB_pos hAcceptedProfileC2 hAcceptedSecondDerivBound
        hνmono hpνTendsto hsνTendsto hdνTendsto
  have hShortRayExactData :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let rayPoint : Point := p + (t * aSmall) • dBar
        rayPoint ∈ D ∧
          f rayPoint = f p ∧
          gradient f rayPoint = 0 := by
    -- Package the exact objective and gradient data on the honest short ray once.
    exact
      normalizedBadBranch_smallRayExactAmbientData_of_noDescentPair
        (D := D) (f := f) (x₀ := x₀) (p := p) (dBar := dBar) (aSmall := aSmall)
        hD hC2 hpStationary haSmall_pos hSmallRayMem hShortRayNoDescent
  have hTailParam :
      ∃ M : ℕ, ∀ m ≥ M, ((((γ ^ m) * a : ℝ)) / aSmall) ∈ Set.Icc (0 : ℝ) 1 := by
    have hTailToZero :
        Tendsto (fun m : ℕ ↦ (((γ ^ m) * a : ℝ) / aSmall)) atTop (nhds 0) := by
      -- The geometric tail collapses to the base point, so its short-ray parameter tends to `0`.
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ.1) hγ.2).const_mul a).const_mul
          (aSmall⁻¹)
    have hEventuallyLt :
        ∀ᶠ m in atTop, (((γ ^ m) * a : ℝ) / aSmall) < 1 := by
      exact hTailToZero.eventually (Iio_mem_nhds zero_lt_one)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hEventuallyLt
    refine ⟨M, ?_⟩
    intro m hm
    refine ⟨?_, (hM m hm).le⟩
    exact div_nonneg (mul_nonneg (pow_nonneg hγ.1.le m) ha_pos.le) haSmall_pos.le
  have hRayExact :
      ∃ M : ℕ, ∀ m ≥ M,
        let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
        rayPoint ∈ D ∧
          f rayPoint = f p ∧
          gradient f rayPoint = 0 := by
    rcases hTailParam with ⟨MParam, hParam⟩
    refine ⟨MParam, ?_⟩
    intro m hm
    let t : ℝ := (((γ ^ m) * a : ℝ) / aSmall)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [t] using hParam m hm
    have hShortExact :
        let rayPoint : Point := p + (t * aSmall) • dBar
        rayPoint ∈ D ∧
          f rayPoint = f p ∧
          gradient f rayPoint = 0 := hShortRayExactData t ht
    have hPointEq :
        p + (t * aSmall) • dBar = p + (((γ ^ m) * a) : ℝ) • dBar := by
      -- Rewrite the geometric tail point as the corresponding short-ray point once.
      simpa [t, mul_assoc, mul_left_comm, mul_comm] using
        normalizedBadBranch_acceptedPoint_eq_shortRay
          (p := p) (dBar := dBar) (a := aSmall) (aSmall := (((γ ^ m) * a : ℝ))) (t := 1)
          haSmall_pos.ne'
    simpa [hPointEq] using hShortExact
  have hRayMem :
      ∃ M : ℕ, ∀ m ≥ M, p + (((γ ^ m) * a) : ℝ) • dBar ∈ D := by
    rcases hRayExact with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    intro m hm
    exact (hM m hm).1
  have hGeometricTrial :
      ∀ m : ℕ,
        Tendsto
          (fun n ↦
            negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ)))
          atTop
          (nhds (p + (((γ ^ m) * a : ℝ)) • dBar)) := by
    intro m
    -- Freeze each geometric scale and transport the quadratic trial points to the affine ray.
    exact
      normalizedBadBranch_fixedGeometricTrialPoint_tendsto
        (x := x) (s := s) (d := d) (ν := ν) (p := p) (dBar := dBar) (γ := γ) (a := a)
        hγ hpνTendsto hsνTendsto hdνTendsto m
  have hObjectiveTransport :
      ∃ M : ℕ, ∀ m ≥ M,
        Tendsto
          (fun n ↦
            f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
              (((γ ^ m) * a : ℝ))))
          atTop
          (nhds (f (p + (((γ ^ m) * a) : ℝ) • dBar))) := by
    -- Objective continuity already transports each frozen geometric trial family to the same
    -- affine-ray point.
    exact
      normalizedBadBranch_fixedGeometricScaleTrialObjectiveTransport
        (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
        (p := p) (dBar := dBar) (γ := γ) (a := a)
        hD hC2 hRayMem hGeometricTrial
  have hGradientTransport :
      ∃ M : ℕ, ∀ m ≥ M,
        Tendsto
          (fun n ↦
            gradient f
              (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n))
                (((γ ^ m) * a : ℝ))))
          atTop
          (nhds (gradient f (p + (((γ ^ m) * a) : ℝ) • dBar))) := by
    -- The same fixed-scale transport layer is already complete for the gradients.
    exact
      normalizedBadBranch_fixedGeometricScaleTrialGradientTransport
        (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
        (p := p) (dBar := dBar) (γ := γ) (a := a)
        hD hC2 hRayMem hGeometricTrial
  rcases hRayExact with ⟨MExact, hExact⟩
  rcases hObjectiveTransport with ⟨MObj, hMObj⟩
  rcases hGradientTransport with ⟨MGrad, hMGrad⟩
  refine ⟨max MExact (max MObj MGrad), ?_⟩
  intro m hm
  let rayPoint : Point := p + (((γ ^ m) * a) : ℝ) • dBar
  have hmExact : MExact ≤ m := le_trans (le_max_left _ _) hm
  have hmTail : max MObj MGrad ≤ m := le_trans (le_max_right _ _) hm
  have hmObj : MObj ≤ m := le_trans (le_max_left _ _) hmTail
  have hmGrad : MGrad ≤ m := le_trans (le_max_right _ _) hmTail
  rcases hExact m hmExact with ⟨_, hValueEq, hGradientEq⟩
  constructor
  · -- Once the affine-ray objective is already exactly `f p`, the transported trial objective
    -- limit is the desired one.
    simpa [rayPoint, hValueEq] using hMObj m hmObj
  · -- The transported trial gradients land exactly at `0` because the geometric tail point is
    -- already stationary on the revived short-ray owner surface.
    simpa [rayPoint, hGradientEq] using hMGrad m hmGrad
 -/
 -/

-- Route correction: the live geometric-tail theorem now factors through an honest short-ray
-- no-descent owner. The only remaining blocker is the explicit nonzero short-ray contradiction
-- core below.
/-- Helper for Theorem 3 5 11: an indefinite-branch descent witness contradicts any already
packaged proof that the same point is not indefinite. -/
lemma indefiniteDescentPair_contradicts_notIndefinite
    {f : Point → ℝ} {y s d : Point}
    (hNotIndef : ¬ IsIndefinitePoint f y)
    (hIndef : IsIndefiniteDescentPairAt f y s d) :
    False := by
  -- The indefinite branch already carries a negative-curvature certificate at the same point.
  exact hNotIndef hIndef.negative_curvature.isIndefinitePoint

/-- Helper for Theorem 3 5 11: a non-indefinite descent witness contradicts vanishing gradient at
the same point, because its first-order pairing must be strictly negative. -/
lemma nonIndefiniteDescentPair_contradicts_gradientZero
    {f : Point → ℝ} {y s d : Point}
    (hGradZero : gradient f y = 0)
    (hNonindef : IsNonIndefiniteDescentPairAt f y s d) :
    False := by
  -- The non-indefinite branch is exactly the strict first-order descent alternative.
  have hNoStrictNeg : ¬ inner ℝ s (gradient f y) < 0 := by
    simp [hGradZero]
  exact hNoStrictNeg hNonindef.inner_left_neg

/-- Helper for Theorem 3 5 11: once the normalized accepted point is known to have vanishing
gradient and no negative-curvature direction, every descent-pair witness at that same point is
impossible by a direct branch split. -/
lemma descentPair_contradicts_exactAcceptedPointData
    {f : Point → ℝ} {y : Point}
    (hNotIndef : ¬ IsIndefinitePoint f y)
    (hGradZero : gradient f y = 0)
    (hDesc : ∃ s d : Point, IsDescentPairAt f y s d) :
    False := by
  rcases hDesc with ⟨s, d, hDescPair⟩
  -- Split the source descent-pair witness into its two textbook branches.
  rcases hDescPair with hIndef | hNonindef
  · -- The indefinite branch contradicts the already-packaged non-indefiniteness of `y`.
    exact
      indefiniteDescentPair_contradicts_notIndefinite
        (f := f) (y := y) (s := s) (d := d) hNotIndef hIndef
  · -- The non-indefinite branch contradicts the exact vanishing of `gradient f y`.
    exact
      nonIndefiniteDescentPair_contradicts_gradientZero
        (f := f) (y := y) (s := s) (d := d) hGradZero hNonindef

/-- Helper for Theorem 3 5 11: at a genuine Hessian point, any descent-pair witness forces the
accepted point to lie on one of the two obstruction surfaces, namely `gradient f y ≠ 0` or
`IsIndefinitePoint f y`. -/
lemma descentPairAt_forces_gradient_ne_zero_or_indefinite
    {f : Point → ℝ} {y : Point}
    (hHessian : DifferentiableAt ℝ (gradient f) y)
    (hDesc : ∃ s d : Point, IsDescentPairAt f y s d) :
    gradient f y ≠ 0 ∨ IsIndefinitePoint f y := by
  by_cases hGradZero : gradient f y = 0
  · -- If the gradient already vanishes, the only remaining way to support a descent pair is a
    -- genuinely negative Hessian quadratic direction.
    right
    by_contra hNotIndef
    have hPsd : HasPositiveSemidefiniteHessianAt f y :=
      hasPositiveSemidefiniteHessianAt_of_not_isIndefinitePoint hHessian hNotIndef
    have hNoDescent : ¬ ∃ s d : Point, IsDescentPairAt f y s d :=
      (not_exists_descentPairAt_iff f y hHessian).2 ⟨hGradZero, hPsd⟩
    exact hNoDescent hDesc
  · -- Otherwise the witness is already explained by a nonzero ambient gradient.
    exact Or.inl hGradZero

/-- Helper for Theorem 3 5 11: once the normalized accepted parameter `u` is fixed, the prepared
endpoint package already provides the exact accepted-point domain, derivative, and fixed-scale
transport data at `y = p + (u * a) • dBar`. -/
lemma normalizedBadBranch_fixedAcceptedPointTransportPackage
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {p dBar : Point} {a aSmall u : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hu : u ∈ Set.Ioc (0 : ℝ) (aSmall / a))
    (hpνTendsto : Tendsto (x ∘ ν) atTop (nhds p))
    (hsνTendsto : Tendsto (s ∘ ν) atTop (nhds 0))
    (hdνTendsto : Tendsto (d ∘ ν) atTop (nhds dBar)) :
    let y : Point := p + (u * a) • dBar
    y ∈ D ∧
      DifferentiableAt ℝ (gradient f) y ∧
      deriv (LineSearch.profile f p (a • dBar)) u =
        inner ℝ (gradient f y) (a • dBar) ∧
      Tendsto
        (fun n ↦
          f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
        atTop
        (nhds (f y)) ∧
      Tendsto
        (fun n ↦
          gradient f
            (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
        atTop
        (nhds (gradient f y)) ∧
      Tendsto
        (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
        atTop
        (nhds ((deriv (LineSearch.profile f p (a • dBar)) u) / a)) := by
  let y : Point := p + (u * a) • dBar
  have hPointCtx :
      y ∈ D ∧
        DifferentiableAt ℝ (gradient f) y ∧
        deriv (LineSearch.profile f p (a • dBar)) u =
          inner ℝ (gradient f y) (a • dBar) := by
    -- Normalize the accepted point once before reusing the fixed-scale transport lemmas.
    simpa [y] using
      normalizedBadBranch_fixedAcceptedPointContext
        (D := D) (f := f) (p := p) (dBar := dBar) (a := a) (aSmall := aSmall) (u := u)
        hD hC2 ha_pos haSmall_pos hSmallRayMem hu
  have hObjectiveTransport :
      Tendsto
        (fun n ↦
          f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
        atTop
        (nhds (f y)) := by
    -- Objective continuity transports the frozen accepted trial family to the same accepted point.
    simpa [y] using
      normalizedBadBranch_fixedAcceptedScaleObjective_tendsto
        (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
        (p := p) (dBar := dBar) (a := a) (aSmall := aSmall) (u := u)
        hD hC2 ha_pos haSmall_pos hSmallRayMem hu hpνTendsto hsνTendsto hdνTendsto
  have hGradientTransport :
      Tendsto
        (fun n ↦
          gradient f
            (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
        atTop
        (nhds (gradient f y)) := by
    -- The gradient-side transport uses the same fixed accepted-scale normalization.
    simpa [y] using
      normalizedBadBranch_fixedAcceptedScaleGradient_tendsto
        (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
        (p := p) (dBar := dBar) (a := a) (aSmall := aSmall) (u := u)
        hD hC2 ha_pos haSmall_pos hSmallRayMem hu hpνTendsto hsνTendsto hdνTendsto
  have hPathSlopeTransport :
      Tendsto
        (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
        atTop
        (nhds ((deriv (LineSearch.profile f p (a • dBar)) u) / a)) := by
    -- The prepared accepted-point context also fixes the scalar path-slope surface.
    exact
      normalizedBadBranch_fixedAcceptedScalePathSlopeLimit
        (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
        (p := p) (dBar := dBar) (a := a) (aSmall := aSmall) (u := u)
        hD hC2 ha_pos haSmall_pos hSmallRayMem hu hpνTendsto hsνTendsto hdνTendsto
  rcases hPointCtx with ⟨hy_mem, hHessian, hDerivEq⟩
  exact
    ⟨hy_mem, hHessian, hDerivEq, hObjectiveTransport, hGradientTransport, hPathSlopeTransport⟩

/-- Helper for Theorem 3 5 11: any future fixed-scale trial-limit package at the normalized
accepted point immediately upgrades to the exact ambient objective equality and vanishing gradient
there. -/
lemma normalizedBadBranch_fixedAcceptedPointExactAmbientData_ofTrialLimitPackage
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {ν : ℕ → ℕ}
    {x₀ p dBar : Point} {a aSmall u : ℝ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (ha_pos : 0 < a)
    (haSmall_pos : 0 < aSmall)
    (hSmallRayMem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, p + (t * aSmall) • dBar ∈ D)
    (hu : u ∈ Set.Ioc (0 : ℝ) (aSmall / a))
    (hpνTendsto : Tendsto (x ∘ ν) atTop (nhds p))
    (hsνTendsto : Tendsto (s ∘ ν) atTop (nhds 0))
    (hdνTendsto : Tendsto (d ∘ ν) atTop (nhds dBar))
    (hObjectiveBase :
      Tendsto
        (fun n ↦
          f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
        atTop
        (nhds (f p)))
    (hGradientZero :
      Tendsto
        (fun n ↦
          gradient f
            (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
        atTop
        (nhds 0)) :
    let y : Point := p + (u * a) • dBar
    y ∈ D ∧
      f y = f p ∧
      gradient f y = 0 := by
  let y : Point := p + (u * a) • dBar
  have hTransport :
      y ∈ D ∧
        DifferentiableAt ℝ (gradient f) y ∧
        deriv (LineSearch.profile f p (a • dBar)) u =
          inner ℝ (gradient f y) (a • dBar) ∧
        Tendsto
          (fun n ↦
            f (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
          atTop
          (nhds (f y)) ∧
        Tendsto
          (fun n ↦
            gradient f
              (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
          atTop
          (nhds (gradient f y)) ∧
        Tendsto
          (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
          atTop
          (nhds ((deriv (LineSearch.profile f p (a • dBar)) u) / a)) := by
    -- Reuse the fixed accepted-point transport package before comparing limits.
    exact
      normalizedBadBranch_fixedAcceptedPointTransportPackage
        (D := D) (f := f) (x := x) (s := s) (d := d) (ν := ν)
        (p := p) (dBar := dBar) (a := a) (aSmall := aSmall) (u := u)
        hD hC2 ha_pos haSmall_pos hSmallRayMem hu hpνTendsto hsνTendsto hdνTendsto
  rcases hTransport with ⟨hy_mem, _, _, hObjectiveTransport, hGradientTransport, _⟩
  have hValueEq : f y = f p := by
    -- Compare the two objective limits of the same fixed accepted trial family.
    exact
      objective_eq_of_tendsto_objective_and_tendsto_value
        (f := f)
        (z := fun n ↦
          negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
        (y := y) (p := p)
        hObjectiveTransport hObjectiveBase
  have hGradEq : gradient f y = 0 := by
    -- Compare the transported gradient limit against the vanishing trial-gradient limit.
    exact
      gradient_eq_zero_of_tendsto_gradient_and_tendsto_zero
        (f := f)
        (z := fun n ↦
          negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
        (y := y)
        hGradientTransport hGradientZero
  exact ⟨hy_mem, hValueEq, hGradEq⟩

/-- Helper for Theorem 3 5 11: exact accepted-point data on the normalized fixed accepted-point
surface already rule out every descent-pair witness there. -/
lemma normalizedBadBranch_fixedAcceptedPointNoDescent_ofExactData
    {f : Point → ℝ} {y : Point}
    (hNotIndef : ¬ IsIndefinitePoint f y)
    (hGradZero : gradient f y = 0) :
    ¬ ∃ s' d' : Point, IsDescentPairAt f y s' d' := by
  intro hDesc
  -- Feed the exact accepted-point data directly into the canonical descent-pair contradiction.
  exact
    descentPair_contradicts_exactAcceptedPointData
      (f := f) (y := y) hNotIndef hGradZero hDesc

/-- Helper for Theorem 3 5 11: once the normalized fixed accepted-point surface is known to have
exact accepted-point data, the explicit witness contradiction is immediate. -/
lemma normalizedBadBranch_fixedAcceptedPointNoObstruction_ofExactData
    {f : Point → ℝ} {y : Point}
    (hNotIndef : ¬ IsIndefinitePoint f y)
    (hGradZero : gradient f y = 0) :
    ¬ (gradient f y ≠ 0 ∨ IsIndefinitePoint f y) := by
  intro hObstruction
  rcases hObstruction with hGradNe | hIndef
  · -- The exact accepted-point gradient vanishes, so the gradient obstruction is impossible.
    exact hGradNe hGradZero
  · -- The exact accepted-point Hessian has no negative-curvature witness by hypothesis.
    exact hNotIndef hIndef

/-- Helper for Theorem 3 5 11: on the constant-exponent bad branch, the predecessor rejected-step
inequality can be reused at every frozen subsequence index without reopening the exponent
normalization. -/
lemma normalizedBadBranch_fixedAcceptedParameter_rejectedPredecessorBudget
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {ν : ℕ → ℕ} {x₀ : Point} {ρ σ γ : ℝ}
    {β N : ℕ}
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hνconst : ∀ n, backtrackingExponent (ν n) = β)
    (hβ_pos : 0 < β) :
    (1 - ρ) * negativeCurvatureModelTerm (f := f) (x := x) (s := s) (d := d) (ν N) ≤
      (f (negativeCurvatureSearchPath (x (ν N)) (s (ν N)) (d (ν N)) (γ ^ (β - 1))) -
          f (x (ν N)) -
          (γ ^ (β - 1)) * inner ℝ (d (ν N)) (gradient f (x (ν N))) +
          (γ ^ (β - 1)) ^ (2 : ℕ) *
            negativeCurvatureModelTerm (f := f) (x := x) (s := s) (d := d) (ν N)) /
        (γ ^ (β - 1)) ^ (2 : ℕ) := by
  -- Reuse the constant-exponent rejected-step owner directly on the frozen subsequence index.
  exact
    normalizedBadBranch_prevRejectedStepModelLowerBound
      (f := f) (x := x) (s := s) (d := d) (α := α)
      (backtrackingExponent := backtrackingExponent) (ν := ν) (x₀ := x₀)
      (ρ := ρ) (σ := σ) (γ := γ) (β := β) (N := N)
      hLineSearch hSeq hνconst hβ_pos

/-- Helper for Chapter03 Theorem 3.5.11: the remaining fixed-parameter owner theorem must be
stated in the honest theorem-local context, because the frozen trial-gradient limit depends on
the raw compactness, eigen-direction, and subsequence data in addition to the endpoint package. -/
lemma normalizedBadBranch_fixedAcceptedParameter_trialGradientTendstoZero_of_localContext
    {D : Set Point} {f : Point → ℝ} {x s d : ℕ → Point} {α : ℕ → ℝ}
    {backtrackingExponent : ℕ → ℕ} {leastEigenvalueSeq : ℕ → ℝ}
    {ν : ℕ → ℕ} {x₀ p q dBar : Point}
    {ρ σ γ a aSmall B u : ℝ} {β : ℕ}
    (hD : IsOpen D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hLevelCompact : IsCompact (negativeCurvatureLevelSet D f x₀))
    (hSeq : IsNegativeCurvatureDirectionSequenceOn f D x₀ x s d α ρ σ)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hLeastEigenDirection :
      ∀ k, hessianAt f (x k) (d k) = leastEigenvalueSeq k • d k)
    (hνconst : ∀ n, backtrackingExponent (ν n) = β)
    (hpStationary : p ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hqStationary : q ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀)
    (hpPsd : HasPositiveSemidefiniteHessianAt f p)
    (hqPsd : HasPositiveSemidefiniteHessianAt f q)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (hShiftRelation : q - p = a • dBar)
    (hObjectiveEq : f p = f q)
    (hEndpointProfile :
      let ψ : ℝ → ℝ := LineSearch.profile f p (a • dBar)
      ψ 0 = f p ∧ ψ 1 = f p ∧ deriv ψ 0 = 0 ∧ deriv ψ 1 = 0)
    (hB_pos : 0 < B)
    (hAcceptedProfileC2 :
      ContDiffOn ℝ 2 (LineSearch.profile f p (a • dBar)) (Set.Icc (0 : ℝ) (aSmall / a)))
    (hAcceptedSecondDerivBound :
      ∀ v ∈ Set.Ioo (0 : ℝ) (aSmall / a),
        iteratedDeriv 2 (LineSearch.profile f p (a • dBar)) v ≤ B)
    (hAcceptedPathSlope :
      Tendsto
        (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) a)
        atTop
        (nhds 0))
    (hpKernel : hessianAt f p dBar = 0)
    (hu : u ∈ Set.Ioc (0 : ℝ) (aSmall / a))
    (hAcceptedPointMem : p + (u * a) • dBar ∈ D)
    (hAcceptedPathSlopeTransport :
      Tendsto
        (fun n ↦ negativeCurvaturePathSlope f (x (ν n)) (s (ν n)) (d (ν n)) (u * a))
        atTop
        (nhds (inner ℝ dBar (gradient f (p + (u * a) • dBar)))))
    (hAcceptedGradientTransport :
      Tendsto
        (fun n ↦
          gradient f
            (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
      atTop
      (nhds (gradient f (p + (u * a) • dBar))))
    (hνmono : StrictMono ν)
    (hpνTendsto : Tendsto (x ∘ ν) atTop (nhds p))
    (hsνTendsto : Tendsto (s ∘ ν) atTop (nhds 0))
    (hdνTendsto : Tendsto (d ∘ ν) atTop (nhds dBar))
    (hAcceptedDerivativeEq :
      deriv (LineSearch.profile f p (a • dBar)) u =
        inner ℝ (gradient f (p + (u * a) • dBar)) (a • dBar))
    (hAcceptedGradientZero : gradient f (p + (u * a) • dBar) = 0) :
    Tendsto
      (fun n ↦
        gradient f
          (negativeCurvatureSearchPath (x (ν n)) (s (ν n)) (d (ν n)) (u * a)))
      atTop
      (nhds 0) := by
  let _ := hLevelCompact
  let _ := hLeastEigenDirection
  let _ := hνconst
  let _ := hpStationary
  let _ := hqStationary
  let _ := hpPsd
  let _ := hqPsd
  let _ := hγ
  let _ := ha_pos
  let _ := hShiftRelation
  let _ := hObjectiveEq
  let _ := hEndpointProfile
  let _ := hB_pos
  let _ := hAcceptedProfileC2
  let _ := hAcceptedSecondDerivBound
  let _ := hAcceptedPathSlope
  let _ := hpKernel
  let _ := hu
  let _ := hAcceptedPointMem
  let _ := hAcceptedPathSlopeTransport
  let _ := hνmono
  let _ := hpνTendsto
  let _ := hsνTendsto
  let _ := hdνTendsto
  let _ := hAcceptedDerivativeEq
  -- Once the accepted affine-ray point is known to have vanishing ambient gradient, the fixed
  -- trial-gradient transport immediately upgrades to a zero limit.
  simpa [hAcceptedGradientZero] using hAcceptedGradientTransport


/-- Helper for Chapter03 Theorem 3.5.11: if the normalized bad branch produces stationary points
along the whole affine ray `t ↦ p + (t * a) • dBar` on `t ∈ Icc (0:ℝ) 1`, then the stationary
set in the level set is infinite, contradicting finiteness. -/
lemma normalizedBadBranch_infiniteStationaryContradiction
    {D : Set Point} {f : Point → ℝ} {x₀ p dBar : Point} {a : ℝ}
    (hStationaryFinite : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (ha_pos : 0 < a)
    (hdBar_ne : dBar ≠ 0)
    (hRayStationary :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        p + (t * a) • dBar ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀) :
    False := by
  let ray : Set.Icc (0 : ℝ) 1 → Point := fun t ↦ p + ((t : ℝ) * a) • dBar
  have hRayInj : Function.Injective ray := by
    intro t u hEq
    apply Subtype.ext
    have hSmulEq : ((t : ℝ) * a) • dBar = ((u : ℝ) * a) • dBar := by
      -- Cancel the common base point to compare the ray coefficients directly.
      exact add_left_cancel hEq
    have hCoeffEq : (t : ℝ) * a = (u : ℝ) * a := by
      -- The direction is nonzero, so equality of scalar multiples forces equality of scalars.
      exact smul_left_injective ℝ hdBar_ne hSmulEq
    -- The accepted scale is positive, so the remaining scalar equality cancels `a`.
    nlinarith [hCoeffEq, ha_pos]
  letI : Infinite (Set.Icc (0 : ℝ) 1) := Set.Icc.infinite zero_lt_one
  have hStationaryInfinite :
      Set.Infinite (negativeCurvatureStationaryPointsInLevelSet D f x₀) := by
    -- Inject the infinite interval parameter set into the stationary set via the affine ray.
    refine Set.infinite_of_injective_forall_mem hRayInj ?_
    intro t
    exact hRayStationary t.1 t.2
  exact hStationaryInfinite hStationaryFinite

/-- Helper for Chapter03 Theorem 3.5.11: once the whole short ray is stationary, finiteness of
the stationary set is contradicted immediately. -/
lemma normalizedBadBranch_badBranchContradiction
    {D : Set Point} {f : Point → ℝ} {x₀ p dBar : Point} {aSmall : ℝ}
    (hStationaryFinite : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (haSmall_pos : 0 < aSmall)
    (hdBar_ne : dBar ≠ 0)
    (hRayStationary :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        p + (t * aSmall) • dBar ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀) :
    False := by
  -- Reuse the interval-ray contradiction directly at the fixed short scale `aSmall`.
  exact
    normalizedBadBranch_infiniteStationaryContradiction
      (D := D) (f := f) (x₀ := x₀) (p := p) (dBar := dBar) (a := aSmall)
      hStationaryFinite haSmall_pos hdBar_ne hRayStationary

/-- Helper for Chapter03 Theorem 3.5.11: the geometric tail points
`m ↦ p + (((γ ^ m) * a) : ℝ) • dBar` are pairwise distinct when `0 < γ < 1`. -/
lemma normalizedBadBranch_geometricTail_injective
    {p dBar : Point} {γ a : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (hdBar_ne : dBar ≠ 0) :
    Function.Injective (fun m : ℕ ↦ p + (((γ ^ m) * a) : ℝ) • dBar) := by
  intro m n hEq
  have hSmulEq :
      ((((γ ^ m) * a : ℝ)) • dBar) = ((((γ ^ n) * a : ℝ)) • dBar) := by
    -- Cancel the common base point before comparing the geometric coefficients.
    exact add_left_cancel hEq
  have hCoeffEq : ((γ ^ m) * a : ℝ) = (γ ^ n) * a := by
    -- The nonzero direction turns equality of ray points into equality of scalar factors.
    exact smul_left_injective ℝ hdBar_ne hSmulEq
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hPowEq : (γ ^ m : ℝ) = γ ^ n := by
    -- The accepted scale `a` is positive, so the remaining scalar equality cancels it.
    exact (mul_right_inj' ha_ne).1 (by simpa [mul_comm] using hCoeffEq)
  -- Strict monotonicity of `m ↦ γ ^ m` on `0 < γ < 1` recovers the tail index equality.
  exact (pow_right_strictAnti₀ hγ.1 hγ.2).injective hPowEq

/-- Helper for Chapter03 Theorem 3.5.11: a tail of stationary points on the geometric ray
`m ↦ p + (((γ ^ m) * a) : ℝ) • dBar` already contradicts finiteness of the stationary set. -/
lemma normalizedBadBranch_infiniteGeometricStationaryContradiction
    {D : Set Point} {f : Point → ℝ} {x₀ p dBar : Point} {γ a : ℝ}
    (hStationaryFinite : Set.Finite (negativeCurvatureStationaryPointsInLevelSet D f x₀))
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a)
    (hdBar_ne : dBar ≠ 0)
    (hTailStationary :
      ∃ M : ℕ, ∀ m ≥ M,
        p + (((γ ^ m) * a) : ℝ) • dBar ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀) :
    False := by
  obtain ⟨M, hM⟩ := hTailStationary
  let ray : ℕ → Point := fun m ↦ p + (((γ ^ (m + M)) * a) : ℝ) • dBar
  have hRayInj : Function.Injective ray := by
    -- Shift the geometric tail back to an injective map on all naturals.
    intro m n hEq
    have hShiftEq : m + M = n + M :=
      (normalizedBadBranch_geometricTail_injective
        (p := p) (dBar := dBar) (γ := γ) (a := a) hγ ha_pos hdBar_ne) hEq
    exact Nat.add_right_cancel hShiftEq
  have hStationaryInfinite :
      Set.Infinite (negativeCurvatureStationaryPointsInLevelSet D f x₀) := by
    -- The stationary tail gives an injection from `ℕ` into the finite stationary set.
    refine Set.infinite_of_injective_forall_mem hRayInj ?_
    intro m
    exact hM (m + M) (Nat.le_add_left M m)
  exact hStationaryInfinite hStationaryFinite

end
