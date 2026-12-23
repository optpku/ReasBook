/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.GoldsteinAcceptedSegmentCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.GoldsteinSecantCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.NormExtractionCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.ObjectiveDropCore
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.AngleCurvatureCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Chapter02 Theorem 2.5.4: along an extracted subsequence with a uniform
gradient lower bound, vanishing objective drops force the normalized Goldstein step
lengths to converge to `0`. -/
lemma goldsteinNormalizedStepSize_tendstoZero
    (A : InexactLineSearchMethod f g)
    (μ ρ ε : ℝ)
    (hε : A.ε = 0)
    (hρ : GoldsteinParameters ρ)
    (hstep :
      ∀ k : ℕ, g (A k) ≠ 0 →
        0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤
            f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
            f (A k) + (1 - ρ) * A.α k * inner ℝ (g (A k)) (A.d k) ≤
            f (A k + A.α k • A.d k))
    (hμ : 0 < μ)
    (hεpos : 0 < ε)
    (hsin_pos : 0 < Real.sin μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hcontinue : ∀ k : ℕ, A.ε < ‖g (A k)‖)
    {φ : ℕ → ℕ}
    (hφfreq : ∀ n : ℕ, ε ≤ ‖g (A (φ n))‖)
    (hdrop_subseq :
      Tendsto (fun n : ℕ ↦ f (A (φ n)) - f (A (φ n + 1))) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ A.α (φ n) * ‖A.d (φ n)‖) atTop (nhds 0) := by
  let hRule : InexactLineSearchMethod.FixedAcceptanceRule A :=
    InexactLineSearchMethod.fixedAcceptanceRule_goldstein ρ hρ hstep
  rcases goldsteinParameters_iff.mp hρ with ⟨hρ_pos, _⟩
  -- Convert the subsequential drop estimate into a direct metric bound on the step length.
  refine Metric.tendsto_atTop.2 ?_
  intro δ hδ
  have hconst_pos : 0 < (ρ * (ε * Real.sin μ)) * δ := by
    exact mul_pos (mul_pos hρ_pos (mul_pos hεpos hsin_pos)) hδ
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
  -- The Goldstein decrease rule and the angle lower bound control the scaled step size.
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
    have hscaled := mul_le_mul_of_nonneg_left h_eps_inner hscale_nonneg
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
  have hβ_nonneg : 0 ≤ A.α (φ n) * ‖A.d (φ n)‖ := by
    exact mul_nonneg hα_pos.le (norm_nonneg _)
  simpa [Real.dist_eq, abs_of_nonneg hα_pos.le, abs_of_nonneg (norm_nonneg _)] using
    h_step_size_small

/-- Helper for Chapter02 Theorem 2.5.4: the normalized Goldstein subsequence data
packages positive step size, the normalized endpoint update, and the unit direction norm. -/
lemma goldsteinNormalizedStepData
    (A : InexactLineSearchMethod f g)
    (ρ : ℝ)
    (hstep :
      ∀ k : ℕ, g (A k) ≠ 0 →
        0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤
            f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
          f (A k) + (1 - ρ) * A.α k * inner ℝ (g (A k)) (A.d k) ≤
            f (A k + A.α k • A.d k))
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hcontinue : ∀ k : ℕ, A.ε < ‖g (A k)‖)
    {φ : ℕ → ℕ} :
    ∀ n : ℕ,
      0 < A.α (φ n) * ‖A.d (φ n)‖ ∧
        A (φ n + 1) =
          A (φ n) + (A.α (φ n) * ‖A.d (φ n)‖) •
            ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) ∧
        ‖((‖A.d (φ n)‖)⁻¹ • A.d (φ n))‖ = 1 := by
  intro n
  rcases hstep (φ n) (hgrad_ne (φ n)) with ⟨hα_pos, _, _⟩
  have hd_ne : A.d (φ n) ≠ 0 := by
    intro hd_zero
    exact (lt_irrefl (0 : ℝ)) <| by
      simpa [hd_zero] using A.descentDirection (φ n) (hcontinue (φ n))
  have hupdate :
      A (φ n + 1) = A (φ n) + A.α (φ n) • A.d (φ n) := by
    simpa [InexactLineSearchMethod.coe_apply] using A.update (φ n) (hcontinue (φ n))
  constructor
  · exact mul_pos hα_pos (norm_pos_iff.mpr hd_ne)
  constructor
  · -- Rewrite the endpoint update through the normalized step length and direction.
    calc
      A (φ n + 1) = A (φ n) + A.α (φ n) • A.d (φ n) := hupdate
      _ =
          A (φ n) + (A.α (φ n) * ‖A.d (φ n)‖) •
            ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) := by
              congr 1
              rw [smul_smul]
              have hnorm_ne : ‖A.d (φ n)‖ ≠ 0 := norm_ne_zero_iff.mpr hd_ne
              have hscalar :
                  (A.α (φ n) * ‖A.d (φ n)‖) * (‖A.d (φ n)‖)⁻¹ = A.α (φ n) := by
                rw [mul_assoc, mul_inv_cancel₀ hnorm_ne, mul_one]
              simp [hscalar]
  · -- The normalized direction keeps unit norm because the descent direction is nonzero.
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hd_ne))]
    field_simp [norm_ne_zero_iff.mpr hd_ne]

/-- Helper for Chapter02 Theorem 2.5.4: each extracted Goldstein step carries a uniform
lower bound on the normalized secant error, which is the contradiction kernel in the
bounded-below branch. -/
lemma goldsteinSecantErrorLowerBound
    (A : InexactLineSearchMethod f g)
    (μ ρ ε : ℝ)
    (hρ : GoldsteinParameters ρ)
    (hstep :
      ∀ k : ℕ, g (A k) ≠ 0 →
        0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤
            f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
          f (A k) + (1 - ρ) * A.α k * inner ℝ (g (A k)) (A.d k) ≤
            f (A k + A.α k • A.d k))
    (hμ : 0 < μ)
    (hεpos : 0 < ε)
    (hsin_pos : 0 < Real.sin μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (hcontinue : ∀ k : ℕ, A.ε < ‖g (A k)‖)
    {φ : ℕ → ℕ}
    (hφfreq : ∀ n : ℕ, ε ≤ ‖g (A (φ n))‖) :
    ∀ n : ℕ,
      ρ * (ε * Real.sin μ) ≤
        |((f (A (φ n + 1)) - f (A (φ n))) / (A.α (φ n) * ‖A.d (φ n)‖)) -
            inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n))| := by
  intro n
  rcases goldsteinParameters_iff.mp hρ with ⟨hρ_pos, _⟩
  rcases hstep (φ n) (hgrad_ne (φ n)) with ⟨_, _, hlower⟩
  rcases goldsteinNormalizedStepData A ρ hstep hgrad_ne hcontinue (φ := φ) n with
    ⟨hβ_pos, _, _⟩
  have hupdate :
      A (φ n + 1) = A (φ n) + A.α (φ n) • A.d (φ n) := by
    simpa [InexactLineSearchMethod.coe_apply] using A.update (φ n) (hcontinue (φ n))
  have hd_ne : A.d (φ n) ≠ 0 := by
    intro hd_zero
    exact (lt_irrefl (0 : ℝ)) <| by
      simpa [hd_zero] using A.descentDirection (φ n) (hcontinue (φ n))
  have hangle_lower :
      ε * Real.sin μ ≤
        -(inner ℝ (g (A (φ n))) (A.d (φ n)) / ‖A.d (φ n)‖) := by
    exact le_neg_inner_div_norm_of_angle_le
      (hφfreq n)
      hd_ne
      hμ
      (h_angle (φ n) (hgrad_ne (φ n)))
  -- Normalize the angle lower bound to the unit direction.
  have hbase_u :
      inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) ≤ -(ε * Real.sin μ) := by
    have hrewrite :
        inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) =
          inner ℝ (g (A (φ n))) (A.d (φ n)) / ‖A.d (φ n)‖ := by
      rw [inner_smul_right, div_eq_mul_inv, mul_comm]
    have hbase_u' :
        ε * Real.sin μ ≤
          -inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) := by
      simpa [hrewrite] using hangle_lower
    linarith
  have hβ_inner :
      (A.α (φ n) * ‖A.d (φ n)‖) *
          inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) =
        A.α (φ n) * inner ℝ (g (A (φ n))) (A.d (φ n)) := by
    rw [inner_smul_right]
    have hnorm_ne : ‖A.d (φ n)‖ ≠ 0 := norm_ne_zero_iff.mpr hd_ne
    calc
      (A.α (φ n) * ‖A.d (φ n)‖) *
            ((‖A.d (φ n)‖)⁻¹ * inner ℝ (g (A (φ n))) (A.d (φ n))) =
          A.α (φ n) * (‖A.d (φ n)‖ * (‖A.d (φ n)‖)⁻¹) *
            inner ℝ (g (A (φ n))) (A.d (φ n)) := by ring
      _ = A.α (φ n) * (1 : ℝ) * inner ℝ (g (A (φ n))) (A.d (φ n)) := by
        rw [mul_inv_cancel₀ hnorm_ne]
      _ = A.α (φ n) * inner ℝ (g (A (φ n))) (A.d (φ n)) := by ring
  -- Rewrite the Goldstein lower inequality in normalized secant form.
  have hlower' :
      f (A (φ n)) +
          (1 - ρ) * (A.α (φ n) * ‖A.d (φ n)‖) *
            inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) ≤
        f (A (φ n + 1)) := by
    calc
      f (A (φ n)) +
          (1 - ρ) * (A.α (φ n) * ‖A.d (φ n)‖) *
            inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n))
          = f (A (φ n)) + (1 - ρ) *
              ((A.α (φ n) * ‖A.d (φ n)‖) *
                inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n))) := by ring
      _ = f (A (φ n)) + (1 - ρ) *
            (A.α (φ n) * inner ℝ (g (A (φ n))) (A.d (φ n))) := by
              rw [hβ_inner]
      _ = f (A (φ n)) + (1 - ρ) * A.α (φ n) *
            inner ℝ (g (A (φ n))) (A.d (φ n)) := by ring
      _ ≤ f (A (φ n + 1)) := by simpa [hupdate] using hlower
  have hsecant_ge :
      (1 - ρ) * inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) ≤
        (f (A (φ n + 1)) - f (A (φ n))) / (A.α (φ n) * ‖A.d (φ n)‖) := by
    refine (le_div_iff₀ hβ_pos).2 ?_
    calc
      (1 - ρ) * inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) *
          (A.α (φ n) * ‖A.d (φ n)‖)
          = (1 - ρ) * (A.α (φ n) * ‖A.d (φ n)‖) *
              inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) := by ring
      _ ≤ f (A (φ n + 1)) - f (A (φ n)) := by linarith [hlower']
  have herror_lower :
      ρ * (ε * Real.sin μ) ≤
        ((f (A (φ n + 1)) - f (A (φ n))) / (A.α (φ n) * ‖A.d (φ n)‖)) -
          inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) := by
    let a : ℝ := inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n))
    let b : ℝ := (f (A (φ n + 1)) - f (A (φ n))) / (A.α (φ n) * ‖A.d (φ n)‖)
    have : ρ * (ε * Real.sin μ) ≤ b - a := by
      nlinarith [hsecant_ge, hbase_u]
    simpa [a, b] using this
  have herror_nonneg :
      0 ≤
        ((f (A (φ n + 1)) - f (A (φ n))) / (A.α (φ n) * ‖A.d (φ n)‖)) -
          inner ℝ (g (A (φ n))) ((‖A.d (φ n)‖)⁻¹ • A.d (φ n)) := by
    have hconst_nonneg : 0 ≤ ρ * (ε * Real.sin μ) := by
      exact le_of_lt (mul_pos hρ_pos (mul_pos hεpos hsin_pos))
    exact le_trans hconst_nonneg herror_lower
  simpa [abs_of_nonneg herror_nonneg] using herror_lower

/-- Helper for Chapter02 Theorem 2.5.4: the lite Goldstein owner closes the bounded-below branch
directly from the accepted-segment and secant-lite support files, keeping the target import
surface smaller than the older duplicate convergence owner. -/
lemma goldsteinBranch_gradientTendstoZero_of_notAtBotLite
    (A : InexactLineSearchMethod f g)
    [IsClosed (initialSublevelSet f A.x0)]
    (μ ρ : ℝ)
    (hε : A.ε = 0)
    (hρ : GoldsteinParameters ρ)
    (hstep :
      ∀ k : ℕ, g (A k) ≠ 0 →
        0 < A.α k ∧
          f (A k + A.α k • A.d k) ≤
            f (A k) + ρ * A.α k * inner ℝ (g (A k)) (A.d k) ∧
          f (A k) + (1 - ρ) * A.α k * inner ℝ (g (A k)) (A.d k) ≤
            f (A k + A.α k • A.d k))
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f A.x0, HasGradientVectorAt f (g y) y)
    (h_gradUniform : UniformContinuousOn g (initialSublevelSet f A.x0))
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, g (A k) ≠ 0 →
        InnerProductGeometry.angle (A.d k) (-(g (A k))) ≤ Real.pi / 2 - μ)
    (hgrad_ne : ∀ k : ℕ, g (A k) ≠ 0)
    (h_not_atBot : ¬ Tendsto (fun k : ℕ ↦ f (A k)) atTop atBot) :
    Tendsto (fun k : ℕ ↦ g (A k)) atTop (nhds 0) := by
  -- Route correction: replay the Goldstein contradiction from the lightweight accepted-segment
  -- and secant owners so the target path no longer imports the duplicate heavy branch file.
  let hRule : InexactLineSearchMethod.FixedAcceptanceRule A :=
    InexactLineSearchMethod.fixedAcceptanceRule_goldstein ρ hρ hstep
  have hmem : ∀ k : ℕ, A k ∈ initialSublevelSet f A.x0 :=
    inexactLineSearchIterates_mem_initialSublevelSet A hε hRule hgrad_ne
  have hgap_tendsto :
      Tendsto (fun k : ℕ ↦ f (A k) - f (A (k + 1))) atTop (nhds 0) :=
    inexactLineSearch_drop_tendsto_zero_of_not_atBot A hε hRule hgrad_ne h_not_atBot
  have hcontinue : ∀ k : ℕ, A.ε < ‖g (A k)‖ := by
    intro k
    rw [hε]
    exact norm_pos_iff.mpr (hgrad_ne k)
  rcases goldsteinParameters_iff.mp hρ with ⟨hρ_pos, _⟩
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
  let β : ℕ → ℝ := fun n ↦ A.α (φ n) * ‖A.d (φ n)‖
  let u : ℕ → E := fun n ↦ (‖A.d (φ n)‖)⁻¹ • A.d (φ n)
  have hdrop_subseq :
      Tendsto (fun n : ℕ ↦ f (A (φ n)) - f (A (φ n + 1))) atTop (nhds 0) := by
    change Tendsto ((fun k : ℕ ↦ f (A k) - f (A (k + 1))) ∘ φ) atTop (nhds 0)
    exact hgap_tendsto.comp hφ_tendsto
  have hβ_tendsto : Tendsto β atTop (nhds 0) := by
    -- The asymptotic core is now owned by a dedicated helper lemma.
    simpa [β] using
      goldsteinNormalizedStepSize_tendstoZero
        A μ ρ ε hε hρ hstep hμ hεpos hsin_pos h_angle hgrad_ne hcontinue
        (φ := φ) hφfreq hdrop_subseq
  have hβ_pos_seq : ∀ n : ℕ, 0 < β n := by
    intro n
    -- Reuse the packaged normalized-step facts instead of rebuilding them inline.
    exact (goldsteinNormalizedStepData A ρ hstep hgrad_ne hcontinue (φ := φ) n).1
  have hstep_segment_seq :
      ∀ n : ℕ, A (φ n + 1) = A (φ n) + β n • u n := by
    intro n
    exact (goldsteinNormalizedStepData A ρ hstep hgrad_ne hcontinue (φ := φ) n).2.1
  have hu_norm_seq : ∀ n : ℕ, ‖u n‖ = 1 := by
    intro n
    exact (goldsteinNormalizedStepData A ρ hstep hgrad_ne hcontinue (φ := φ) n).2.2
  have hsegment_eventually :
      ∃ N0, ∀ n ≥ N0, ∀ s ∈ Set.Icc (0 : ℝ) (β n),
        A (φ n) + s • u n ∈ initialSublevelSet f A.x0 := by
    rcases goldsteinEventuallyAcceptedSegment_memInitialSublevelSetLite
        A μ ρ ε hε hρ hstep h_hasGradient h_gradUniform hμ h_angle hgrad_ne hεpos
        hβ_tendsto hφfreq hstep_segment_seq with
      ⟨N0, hN0⟩
    refine ⟨N0, ?_⟩
    intro n hn s hs
    simpa [β, u] using hN0 n hn s hs
  have hsecant_approx :
      ∀ ε' > 0, ∃ N, ∀ n ≥ N,
        |((f (A (φ n + 1)) - f (A (φ n))) / β n) -
            inner ℝ (g (A (φ n))) (u n)| < ε' :=
    acceptedNormalizedSecantApprox_eventuallyLite
      A h_hasGradient h_gradUniform hmem β u hβ_tendsto hβ_pos_seq hu_norm_seq
      hsegment_eventually hstep_segment_seq
  let ε' : ℝ := ρ * (ε * Real.sin μ) / 2
  have hε'_pos : 0 < ε' := by
    have hconst_pos : 0 < ρ * (ε * Real.sin μ) := by
      exact mul_pos hρ_pos (mul_pos hεpos hsin_pos)
    dsimp [ε']
    linarith
  obtain ⟨N, hN⟩ := hsecant_approx ε' hε'_pos
  have habs_lower :
      ρ * (ε * Real.sin μ) ≤
        |((f (A (φ N + 1)) - f (A (φ N))) / β N) -
          inner ℝ (g (A (φ N))) (u N)| := by
    -- The pointwise contradiction kernel is now factored out of the main theorem.
    simpa [β, u] using
      goldsteinSecantErrorLowerBound
        A μ ρ ε hρ hstep hμ hεpos hsin_pos h_angle hgrad_ne hcontinue
        (φ := φ) hφfreq N
  have habs_upper_lt :
      |((f (A (φ N + 1)) - f (A (φ N))) / β N) -
        inner ℝ (g (A (φ N))) (u N)| <
        ρ * (ε * Real.sin μ) := by
    have hsecant_small : |((f (A (φ N + 1)) - f (A (φ N))) / β N) -
        inner ℝ (g (A (φ N))) (u N)| < ε' :=
      hN N le_rfl
    have hε'_lt : ε' < ρ * (ε * Real.sin μ) := by
      have hconst_pos : 0 < ρ * (ε * Real.sin μ) := by
        exact mul_pos hρ_pos (mul_pos hεpos hsin_pos)
      dsimp [ε']
      linarith
    exact lt_trans hsecant_small hε'_lt
  exact (not_lt_of_ge habs_lower) habs_upper_lt

end Theorem254
