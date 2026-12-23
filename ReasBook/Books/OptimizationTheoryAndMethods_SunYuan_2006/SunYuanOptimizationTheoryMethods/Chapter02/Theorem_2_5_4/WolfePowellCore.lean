/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.NormExtractionCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.ObjectiveDropCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.AngleCurvatureCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Chapter02 Theorem 2.5.4: on the fixed Wolfe-Powell branch, excluding the
`f (A k) ⟶ -∞` branch forces the gradients to converge to `0`. -/
lemma wolfePowellBranch_gradientTendstoZero_of_notAtBot
    (A : InexactLineSearchMethod f g)
    (μ ρ σ : ℝ)
    (hε : A.ε = 0)
    (hρσ : WolfePowellParameters ρ σ)
    (hstep :
      ∀ k : ℕ, g (A k) ≠ 0 →
        0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤
            f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
          σ * inner ℝ (g (A k)) (A.d k) ≤
            inner ℝ (g (A (k + 1))) (A.d k))
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (h_not_atBot : ¬ Tendsto (fun k : ℕ ↦ f (A k)) atTop atBot) :
    Tendsto (fun k : ℕ ↦ g (A k)) atTop (nhds 0) := by
  let hRule : InexactLineSearchMethod.FixedAcceptanceRule A :=
    InexactLineSearchMethod.fixedAcceptanceRule_wolfePowell ρ σ hρσ hstep
  have hmem : ∀ k : ℕ, A k ∈ initialSublevelSet f A.x0 :=
    inexactLineSearchIterates_mem_initialSublevelSet A hε hRule hgrad_ne
  have hgap_tendsto :
      Tendsto (fun k : ℕ ↦ f (A k) - f (A (k + 1))) atTop (nhds 0) :=
    inexactLineSearch_drop_tendsto_zero_of_not_atBot A hε hRule hgrad_ne h_not_atBot
  have hcontinue : ∀ k : ℕ, A.ε < ‖g (A k)‖ := by
    intro k
    rw [hε]
    exact norm_pos_iff.mpr (hgrad_ne k)
  rcases wolfePowellParameters_iff.mp hρσ with ⟨hρ_pos, _, hσ_lt_one⟩
  by_contra hgrad_not
  obtain ⟨ε, hεpos, hfreq⟩ :=
    frequently_norm_ge_of_not_tendsto_zero (fun k : ℕ ↦ g (A k)) hgrad_not
  obtain ⟨φ, hφmono, hφfreq⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hφ_tendsto : Tendsto φ atTop atTop := hφmono.tendsto_atTop
  have hmu_le_pi_div_two : μ ≤ Real.pi / 2 := by
    have hang_nonneg : 0 ≤ InnerProductGeometry.angle (A.d 0) (-(g (A 0))) :=
      InnerProductGeometry.angle_nonneg _ _
    have hang_le : InnerProductGeometry.angle (A.d 0) (-(g (A 0))) ≤ Real.pi / 2 - μ :=
      h_angle 0 (hgrad_ne 0)
    linarith
  have hmu_lt_pi : μ < Real.pi := by
    linarith [Real.pi_pos, hmu_le_pi_div_two]
  have hsin_pos : 0 < Real.sin μ :=
    Real.sin_pos_of_pos_of_lt_pi hμ hmu_lt_pi
  have hdrop_subseq :
      Tendsto (fun n : ℕ ↦ f (A (φ n)) - f (A (φ n + 1))) atTop (nhds 0) := by
    change Tendsto ((fun k : ℕ ↦ f (A k) - f (A (k + 1))) ∘ φ) atTop (nhds 0)
    exact hgap_tendsto.comp hφ_tendsto
  have h_dist_subseq :
      Tendsto (fun n : ℕ ↦ dist (A (φ n)) (A (φ n + 1))) atTop (nhds 0) := by
    refine Metric.tendsto_atTop.2 ?_
    intro δ hδ
    have hconst_pos : 0 < (ρ * (ε * Real.sin μ)) * δ := by
      positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdrop_subseq ((ρ * (ε * Real.sin μ)) * δ) hconst_pos
    refine ⟨N, ?_⟩
    intro n hn
    rcases hstep (φ n) (hgrad_ne (φ n)) with ⟨hα_pos, h_dec, _⟩
    have hupdate : A (φ n + 1) = A (φ n) + A.α (φ n) • A.d (φ n) := by
      simpa [InexactLineSearchMethod.coe_apply] using A.update (φ n) (hcontinue (φ n))
    have hd_ne : A.d (φ n) ≠ 0 := by
      intro hd_zero
      exact (lt_irrefl (0 : ℝ)) <| by
        simpa [hd_zero] using A.descentDirection (φ n) (hcontinue (φ n))
    have hdrop_nonneg :
        0 ≤ f (A (φ n)) - f (A (φ n + 1)) := by
      exact sub_nonneg.mpr
        (inexactLineSearch_step_value_nonincrease A hε hRule (hgrad_ne (φ n)))
    have h_small_drop :
        f (A (φ n)) - f (A (φ n + 1)) < (ρ * (ε * Real.sin μ)) * δ := by
      simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hdrop_nonneg] using hN n hn
    have hangle_lower :
        ε * Real.sin μ ≤
          -(inner ℝ (g (A (φ n))) (A.d (φ n)) / ‖A.d (φ n)‖) := by
      exact le_neg_inner_div_norm_of_angle_le
        (hφfreq n)
        hd_ne
        hμ
        (h_angle (φ n) (hgrad_ne (φ n)))
    have h_step_gap :
        ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n)))) ≤
          f (A (φ n)) - f (A (φ n + 1)) := by
      have h_dec_explicit :
          f (A (φ n + 1)) ≤
            f (A (φ n)) +
              ρ * A.α (φ n) * inner ℝ (g (A (φ n))) (A.d (φ n)) := by
        simpa [hupdate] using h_dec
      have h_aux :
          f (A (φ n + 1)) +
              ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n)))) ≤
            f (A (φ n)) := by
        calc
          f (A (φ n + 1)) +
                ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n)))) ≤
              f (A (φ n)) +
                (ρ * A.α (φ n) * inner ℝ (g (A (φ n))) (A.d (φ n)) +
                  ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n))))) := by
                    simpa [add_assoc, add_left_comm, add_comm] using
                      add_le_add_right h_dec_explicit
                        (ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n)))))
          _ = f (A (φ n)) := by ring
      exact (le_sub_iff_add_le).2 <| by
        simpa [add_assoc, add_left_comm, add_comm] using h_aux
    have h_eps_inner :
        (ε * Real.sin μ) * ‖A.d (φ n)‖ ≤
          -(inner ℝ (g (A (φ n))) (A.d (φ n))) := by
      exact (le_div_iff₀ (norm_pos_iff.mpr hd_ne)).mp <| by
        simpa [neg_div] using hangle_lower
    have h_scaled_gap :
        (ρ * (ε * Real.sin μ)) * (A.α (φ n) * ‖A.d (φ n)‖) ≤
          f (A (φ n)) - f (A (φ n + 1)) := by
      have hscale_nonneg : 0 ≤ ρ * A.α (φ n) := le_of_lt (mul_pos hρ_pos hα_pos)
      have hscaled :=
        mul_le_mul_of_nonneg_left h_eps_inner hscale_nonneg
      have hscaled' :
          (ρ * (ε * Real.sin μ)) * (A.α (φ n) * ‖A.d (φ n)‖) ≤
            ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n)))) := by
        calc
          (ρ * (ε * Real.sin μ)) * (A.α (φ n) * ‖A.d (φ n)‖) =
              ρ * A.α (φ n) * ((ε * Real.sin μ) * ‖A.d (φ n)‖) := by ring
          _ ≤ ρ * A.α (φ n) * (-(inner ℝ (g (A (φ n))) (A.d (φ n)))) := hscaled
      exact le_trans hscaled' h_step_gap
    have h_step_size_small :
        A.α (φ n) * ‖A.d (φ n)‖ < δ := by
      have hscaled_small :
          (ρ * (ε * Real.sin μ)) * (A.α (φ n) * ‖A.d (φ n)‖) <
            (ρ * (ε * Real.sin μ)) * δ := by
        exact lt_of_le_of_lt h_scaled_gap h_small_drop
      exact lt_of_mul_lt_mul_left hscaled_small (by positivity)
    have hdist_eq :
        dist (A (φ n)) (A (φ n + 1)) = A.α (φ n) * ‖A.d (φ n)‖ := by
      calc
        dist (A (φ n)) (A (φ n + 1)) = ‖A.α (φ n) • A.d (φ n)‖ := by
          rw [dist_comm, dist_eq_norm, hupdate, add_sub_cancel_left]
        _ = |A.α (φ n)| * ‖A.d (φ n)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = A.α (φ n) * ‖A.d (φ n)‖ := by rw [abs_of_pos hα_pos]
    have hdist_small :
        dist (A (φ n)) (A (φ n + 1)) < δ := by
      simpa [hdist_eq] using h_step_size_small
    have hdist_nonneg : 0 ≤ dist (A (φ n)) (A (φ n + 1)) := dist_nonneg
    simpa [Real.dist_eq, abs_of_nonneg hdist_nonneg] using hdist_small
  have h_grad_diff_subseq :
      Tendsto
        (fun n : ℕ ↦ g (A (φ n + 1)) - g (A (φ n)))
        atTop
        (nhds 0) := by
    refine Metric.tendsto_atTop.2 ?_
    intro ε' hε'
    rcases (Metric.uniformContinuousOn_iff.mp h_gradUniform) ε' hε' with ⟨δ, hδ, hδ_spec⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h_dist_subseq δ hδ
    refine ⟨N, ?_⟩
    intro n hn
    have hxφ : A (φ n) ∈ initialSublevelSet f A.x0 := hmem (φ n)
    have hxφ_succ : A (φ n + 1) ∈ initialSublevelSet f A.x0 := hmem (φ n + 1)
    have hdist_small : dist (A (φ n)) (A (φ n + 1)) < δ := by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN n hn
    have h_close :
        dist (g (A (φ n + 1))) (g (A (φ n))) < ε' :=
      hδ_spec (A (φ n + 1)) hxφ_succ (A (φ n)) hxφ (by simpa [dist_comm] using hdist_small)
    simpa [dist_eq_norm] using h_close
  have h_norm_grad_diff_subseq :
      Tendsto (fun n : ℕ ↦ ‖g (A (φ n + 1)) - g (A (φ n))‖) atTop (nhds 0) := by
    simpa using h_grad_diff_subseq.norm
  have hdiff_const_pos : 0 < (1 - σ) * (ε * Real.sin μ) := by
    positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h_norm_grad_diff_subseq
    ((1 - σ) * (ε * Real.sin μ)) hdiff_const_pos
  have h_lower_at_N :
      (1 - σ) * (ε * Real.sin μ) ≤ ‖g (A (φ N + 1)) - g (A (φ N))‖ := by
    rcases hstep (φ N) (hgrad_ne (φ N)) with ⟨_, _, hcurv⟩
    have hd_ne : A.d (φ N) ≠ 0 := by
      intro hd_zero
      exact (lt_irrefl (0 : ℝ)) <| by
        simpa [hd_zero] using A.descentDirection (φ N) (hcontinue (φ N))
    have hdesc : inner ℝ (g (A (φ N))) (A.d (φ N)) < 0 :=
      A.descentDirection (φ N) (hcontinue (φ N))
    have hcurv_lower :
        (1 - σ) *
            (-(inner ℝ (g (A (φ N))) (A.d (φ N)) / ‖A.d (φ N)‖)) ≤
          ‖g (A (φ N + 1)) - g (A (φ N))‖ :=
      wolfePowellCurvature_difference_norm_lower_bound hcurv hdesc
    have hangle_lower :
        ε * Real.sin μ ≤
          -(inner ℝ (g (A (φ N))) (A.d (φ N)) / ‖A.d (φ N)‖) := by
      exact le_neg_inner_div_norm_of_angle_le
        (hφfreq N)
        hd_ne
        hμ
        (h_angle (φ N) (hgrad_ne (φ N)))
    have hscale_nonneg : 0 ≤ 1 - σ := le_of_lt (sub_pos.mpr hσ_lt_one)
    have hscaled := mul_le_mul_of_nonneg_left hangle_lower hscale_nonneg
    exact le_trans (by simpa [mul_assoc] using hscaled) hcurv_lower
  have h_upper_at_N :
      ‖g (A (φ N + 1)) - g (A (φ N))‖ < (1 - σ) * (ε * Real.sin μ) := by
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
  exact (not_lt_of_ge h_lower_at_N) h_upper_at_N

end Theorem254
