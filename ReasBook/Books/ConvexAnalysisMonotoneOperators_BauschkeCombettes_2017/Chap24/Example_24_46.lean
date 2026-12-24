/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Example_13_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Example_24_43

namespace ERealFunction

noncomputable section

private theorem negativeFermiDiracEntropy_ne_bot (ξ : ℝ) :
    negativeFermiDiracEntropy ξ ≠ ⊥ := by
  by_cases hξ : 0 < ξ ∧ ξ < 1
  · rw [negativeFermiDiracEntropy, if_pos hξ]
    exact EReal.coe_ne_bot _
  · by_cases hx01 : ξ = 0 ∨ ξ = 1
    · rw [negativeFermiDiracEntropy, if_neg hξ, if_pos hx01]
      simp
    · rw [negativeFermiDiracEntropy, if_neg hξ, if_neg hx01]
      simp

private theorem negativeFermiDiracEntropy_minus_half_sq_isProper :
    IsProper
      (fun ξ : ℝ ↦
        negativeFermiDiracEntropy ξ +
          ((-(1 / 2 : ℝ) * ξ ^ (2 : ℕ) : ℝ) : EReal)) := by
  refine ⟨?_, ?_⟩
  · intro ξ
    exact EReal.add_ne_bot_iff.2 ⟨negativeFermiDiracEntropy_ne_bot ξ, EReal.coe_ne_bot _⟩
  · refine ⟨0, ?_⟩
    simp [dom, negativeFermiDiracEntropy]

/-- The `]-∞,+∞]`-valued tilt of the Chapter 13 negative Fermi--Dirac entropy by
`ξ ↦ -ξ² / 2`. -/
def negativeFermiDiracEntropy_minus_half_sq : ℝ → Set.Ioi (⊥ : EReal) :=
  properIoi
    (fun ξ : ℝ ↦
      negativeFermiDiracEntropy ξ +
        ((-(1 / 2 : ℝ) * ξ ^ (2 : ℕ) : ℝ) : EReal))
    negativeFermiDiracEntropy_minus_half_sq_isProper

/-- Coercing `negativeFermiDiracEntropy_minus_half_sq` back to `EReal` recovers the tilted
negative Fermi--Dirac entropy. -/
@[simp] theorem negativeFermiDiracEntropy_minus_half_sq_apply (ξ : ℝ) :
    (negativeFermiDiracEntropy_minus_half_sq ξ : EReal) =
      negativeFermiDiracEntropy ξ +
        ((-(1 / 2 : ℝ) * ξ ^ (2 : ℕ) : ℝ) : EReal) :=
  rfl

/-- Helper for Example 24.46: on `[0,1]` the tilted entropy is given by one real formula, because
`0 log 0 = 0` in Lean. -/
private theorem tiltedEntropy_apply_of_mem_Icc {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    (negativeFermiDiracEntropy_minus_half_sq ξ : EReal) =
      ((ξ * Real.log ξ + (1 - ξ) * Real.log (1 - ξ) - ξ ^ 2 / 2 : ℝ) : EReal) := by
  have hentropy : negativeFermiDiracEntropy ξ =
      ((ξ * Real.log ξ + (1 - ξ) * Real.log (1 - ξ) : ℝ) : EReal) := by
    unfold negativeFermiDiracEntropy
    rcases hξ.1.eq_or_lt with rfl | h0
    · simp
    · rcases hξ.2.eq_or_lt with rfl | h1
      · simp
      · rw [if_pos ⟨h0, h1⟩]
  rw [negativeFermiDiracEntropy_minus_half_sq_apply, hentropy, ← EReal.coe_add]
  congr 1
  ring

/-- Helper for Example 24.46: outside `[0,1]` the tilted entropy equals `⊤`. -/
private theorem tiltedEntropy_apply_of_not_mem_Icc {ξ : ℝ} (hξ : ξ ∉ Set.Icc (0 : ℝ) 1) :
    (negativeFermiDiracEntropy_minus_half_sq ξ : EReal) = ⊤ := by
  have h0 : ¬(0 < ξ ∧ ξ < 1) := fun h ↦ hξ ⟨h.1.le, h.2.le⟩
  have h1 : ¬(ξ = 0 ∨ ξ = 1) := by
    rintro (rfl | rfl) <;> exact hξ (by norm_num)
  rw [negativeFermiDiracEntropy_minus_half_sq_apply, negativeFermiDiracEntropy, if_neg h0,
    if_neg h1]
  exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)

/-- Helper for Example 24.46: the Hellinger lower bound for one term of the relative entropy. -/
private theorem sqrt_sub_sqrt_sq_add_sub_le {p y : ℝ} (hp : 0 < p) (hy : 0 ≤ y) :
    (Real.sqrt y - Real.sqrt p) ^ 2 + (y - p) ≤ y * Real.log y - y * Real.log p := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [Real.sq_sqrt hp.le]
  have hsy := Real.sqrt_pos.2 hy
  have hsp := Real.sqrt_pos.2 hp
  -- Apply `log t ≤ t - 1` to `t = √p / √y`.
  have hlog := Real.log_le_sub_one_of_pos (div_pos hsp hsy)
  rw [Real.log_div hsp.ne' hsy.ne', Real.log_sqrt hp.le, Real.log_sqrt hy.le] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hy.le
  have hcancel : y * (Real.sqrt p / Real.sqrt y) = Real.sqrt y * Real.sqrt p := by
    rw [mul_div_assoc', div_eq_iff hsy.ne']
    nlinarith [Real.mul_self_sqrt hy.le]
  rw [mul_sub, mul_sub, hcancel] at hmul
  nlinarith [Real.sq_sqrt hy.le, Real.sq_sqrt hp.le]

/-- Helper for Example 24.46: on `[0,1]`, squared distances are at most four times the squared
distances of the square roots. -/
private theorem sub_sq_le_four_mul_sqrt_sub_sqrt_sq {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (u - v) ^ 2 ≤ 4 * (Real.sqrt u - Real.sqrt v) ^ 2 := by
  have hu1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.2 hu.2
  have hv1 : Real.sqrt v ≤ 1 := Real.sqrt_le_one.2 hv.2
  have hfactor : (u - v) ^ 2 =
      (Real.sqrt u + Real.sqrt v) ^ 2 * (Real.sqrt u - Real.sqrt v) ^ 2 := by
    rw [← mul_pow, ← sq_sub_sq, Real.sq_sqrt hu.1, Real.sq_sqrt hv.1]
  rw [hfactor]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]

/-- Helper for Example 24.46: on `[0,1]`, the tilted entropy lies above its tangent line at every
interior point `p`, whose slope is `log p - log (1 - p) - p`. -/
private theorem tiltedEntropy_supporting_line {p y : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (p * Real.log p + (1 - p) * Real.log (1 - p) - p ^ 2 / 2) +
        (Real.log p - Real.log (1 - p) - p) * (y - p) ≤
      y * Real.log y + (1 - y) * Real.log (1 - y) - y ^ 2 / 2 := by
  have hp' : (1 - p) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hy' : (1 - y) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h1 := sqrt_sub_sqrt_sq_add_sub_le hp.1 hy.1
  have h2 := sqrt_sub_sqrt_sq_add_sub_le (sub_pos.2 hp.2) hy'.1
  have h3 := sub_sq_le_four_mul_sqrt_sub_sqrt_sq hy (Set.Ioo_subset_Icc_self hp)
  have h4 := sub_sq_le_four_mul_sqrt_sub_sqrt_sq hy' hp'
  have h5 : (1 - y - (1 - p)) ^ 2 = (y - p) ^ 2 := by ring
  rw [h5] at h4
  -- The relative entropy of `(y, 1 - y)` with respect to `(p, 1 - p)` is at least `(y - p)² / 2`.
  linarith

/-- The negative Fermi--Dirac entropy tilt from Example 24.46 belongs to `Γ₀(ℝ)`. -/
theorem negativeFermiDiracEntropy_minus_half_sq_mem_gammaZero :
    negativeFermiDiracEntropy_minus_half_sq ∈ Γ₀(ℝ) := by
  refine mem_gammaZero_of_continuousOn_of_convexOn_of_eq_top (C := Set.Icc (0 : ℝ) 1)
    (f := fun ξ : ℝ ↦ ξ * Real.log ξ + (1 - ξ) * Real.log (1 - ξ) - ξ ^ 2 / 2)
    ⟨0, by norm_num⟩ isClosed_Icc ?_ ?_ (fun _ hx ↦ tiltedEntropy_apply_of_mem_Icc hx)
    (fun _ hx ↦ tiltedEntropy_apply_of_not_mem_Icc hx)
  · have hlog : Continuous fun ξ : ℝ ↦ (1 - ξ) * Real.log (1 - ξ) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact ((Real.continuous_mul_log.add hlog).sub (by fun_prop)).continuousOn
  · refine convexOn_of_forall_mem_interior_exists_supporting_line (convex_Icc _ _) fun z hz ↦ ?_
    rw [interior_Icc] at hz
    exact ⟨_, fun y hy ↦ tiltedEntropy_supporting_line hz hy⟩

/-- Example 24.46: the proximity operator of the negative Fermi--Dirac entropy tilt is the
canonical sigmoid function `Real.sigmoid`. -/
theorem prox_negativeFermiDiracEntropy_minus_half_sq_eq_sigmoid
    (hγ : negativeFermiDiracEntropy_minus_half_sq ∈ Γ₀(ℝ)) :
    Prox[negativeFermiDiracEntropy_minus_half_sq, hγ] = Real.sigmoid := by
  funext ξ
  symm
  refine (eq_proximityOperator_iff_sub_mem_subdifferential hγ ξ _).2 ?_
  have hmem : Real.sigmoid ξ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sigmoid_pos ξ, Real.sigmoid_lt_one ξ⟩
  -- The sigmoid inverts the logit: `log p - log (1 - p) = ξ`.
  have hslope : Real.log (Real.sigmoid ξ) - Real.log (1 - Real.sigmoid ξ) = ξ := by
    have hden : 0 < 1 + Real.exp (-ξ) := by positivity
    have hone : 1 - Real.sigmoid ξ = Real.exp (-ξ) * Real.sigmoid ξ := by
      rw [Real.sigmoid_def]
      field_simp
      ring
    rw [hone, Real.log_mul (Real.exp_pos _).ne' hmem.1.ne', Real.log_exp]
    ring
  generalize Real.sigmoid ξ = p at hmem hslope ⊢
  rw [mem_subdifferential_iff]
  intro y
  change ((inner ℝ (y - p) (ξ - p) : ℝ) : EReal) +
    (negativeFermiDiracEntropy_minus_half_sq p : EReal) ≤
      (negativeFermiDiracEntropy_minus_half_sq y : EReal)
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · have hline := tiltedEntropy_supporting_line hmem hy
    rw [hslope] at hline
    rw [tiltedEntropy_apply_of_mem_Icc hy,
      tiltedEntropy_apply_of_mem_Icc (Set.Ioo_subset_Icc_self hmem), ← EReal.coe_add,
      EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial]
    linarith
  · rw [tiltedEntropy_apply_of_not_mem_Icc hy]
    exact le_top

/-- Example 24.46: equivalently, the proximity operator of the negative Fermi--Dirac entropy tilt
is the textbook logistic cumulative function `ξ ↦ 1 / (1 + exp (-ξ))`. -/
theorem prox_negativeFermiDiracEntropy_minus_half_sq_eq_logistic_cdf
    (hγ : negativeFermiDiracEntropy_minus_half_sq ∈ Γ₀(ℝ)) :
    Prox[negativeFermiDiracEntropy_minus_half_sq, hγ] =
      fun ξ : ℝ ↦ 1 / (1 + Real.exp (-ξ)) := by
  rw [prox_negativeFermiDiracEntropy_minus_half_sq_eq_sigmoid hγ]
  ext ξ
  simp [Real.sigmoid_def]

end

end ERealFunction
