/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_6.Profile.Exponential

/-! # The one-dimensional centred density bound in Lemma 3.2.6 -/

noncomputable section
namespace SliceProfile.Original

open Real Set Filter MeasureTheory
open scoped ENNReal

variable {a b : ℝ} {f : ℝ → ℝ}

lemma interpolation {F : ℝ → ℝ} (hf : ∀ x, 0 ≤ F x) (h0 : 0 < F 0)
    {k : ℝ} (h : ∀ x, F x ≤ F 0 * exp (k*x))
    (x y u v : ℝ) (hu : 0 < u) (hv : 0 < v) (hs : u+v=1) (he : u*x+v*y=0) :
    F x ^ u * F y ^ v ≤ F 0 := by
  refine (mul_le_mul (Real.rpow_le_rpow (hf x) (h x) hu.le)
    (Real.rpow_le_rpow (hf y) (h y) hv.le)
    (Real.rpow_nonneg (hf y) _) (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
  rw [Real.mul_rpow h0.le (exp_pos _).le, Real.mul_rpow h0.le (exp_pos _).le,
    mul_mul_mul_comm, ← Real.rpow_add h0, hs, Real.rpow_one,
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  rw [show k*x*u+k*y*v = 0 by linear_combination k * he, Real.exp_zero, mul_one]

theorem mass_bound (hab : (0:ℝ) ∈ Ioo a b) (hi : Integrable f)
    (ho : ∀ t, t ∉ Ioo a b → f t = 0)
    (hp : ∀ t ∈ Ioo a b, 0 < f t)
    (hl : ConcaveOn ℝ (Ioo a b) (fun t => log (f t)))
    (hz : ∫ t, t * f t = 0) :
    (∫ t, f t) * exp (-1) ≤ tail f 0 := by
  have hn : ∀ t, 0 ≤ f t := by
    intro t
    by_cases h : t ∈ Ioo a b
    · exact (hp t h).le
    · exact (ho t h).ge
  let μ := volume.withDensity (fun x => ENNReal.ofReal (f x))
  letI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have he (s : Set ℝ) (hs : MeasurableSet s) :
      μ.real s = ∫ t in s, f t := by
    rw [Measure.real_def, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall hn),
      ENNReal.toReal_ofReal (integral_nonneg hn)]
  have he' (x : ℝ) : μ.real {t | x < t} = tail f x := he _ measurableSet_Ioi
  have he₀ : μ.real univ = ∫ t, f t := by simpa using he univ MeasurableSet.univ
  have ha : ∀ᵐ t ∂μ, t ∈ Ioo a b := by
    rw [ae_iff]
    change μ (Ioo a b)ᶜ = 0
    rw [withDensity_apply _ measurableSet_Ioo.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with t ht
    simp [ho t ht]
  have hi' : Integrable (fun t : ℝ => t) μ := by
    apply (integrable_const (μ := μ) (|a| + |b|)).mono measurable_id.aestronglyMeasurable
    filter_upwards [ha] with t ht
    change ‖t‖ ≤ ‖|a|+|b|‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |a|+|b|)]
    exact abs_le.mpr ⟨by linarith [ht.1,neg_le_abs a,abs_nonneg b],
      by linarith [ht.2,le_abs_self b,abs_nonneg a]⟩
  have hz' : ∫ t, t ∂μ = 0 := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine Eq.trans (integral_congr_ae ?_) hz
    exact Eventually.of_forall fun t => by simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn t), mul_comm]
  obtain ⟨k, hk⟩ := exp_support hab hi ho hp hl
  rw [← he₀, ← he']
  apply Grunbaum.centered_tail hi' hz'
  · refine ⟨a,hab.1,measureReal_congr ?_⟩
    filter_upwards [ha] with t ht
    exact propext (iff_of_true ht.1 (mem_univ t))
  · have hu := hab.2
    refine ⟨b/2,half_pos hu,?_⟩
    rw [he']
    exact tail_pos hi ho hp ⟨hab.1.trans (half_pos hu), half_lt_self hu⟩
  · intro x y u v hu hv hs heq
    rw [he', he', he']
    exact interpolation (F := tail f) (k := k) (fun t => integral_nonneg hn) (tail_pos hi ho hp hab)
      hk x y u v hu hv hs heq

/-- No choice of mode or secant slopes is needed. Endpoint values may be arbitrary. -/
theorem ratio (hab : (0:ℝ) ∈ Ioo a b)
    (ho : ∀ ⦃t : ℝ⦄, t ∉ Icc a b → f t = 0)
    (hp : ∀ ⦃t : ℝ⦄, t ∈ Ioo a b → 0 < f t)
    (hl : ConcaveOn ℝ (Ioo a b) (fun t => log (f t)))
    (hm : 0 < ∫ t, f t) (hz : ∫ t, t * f t = 0) :
    (∫ t in Iic 0, f t) / (∫ t, f t) ≤ 1 - exp (-1) := by
  have hi : Integrable f := by
    by_contra h
    rw [integral_undef h] at hm
    exact lt_irrefl _ hm
  let g := (Ioo a b).indicator f
  have hg : g =ᵐ[volume] f := by
    have hx (c : ℝ) : ∀ᵐ t ∂volume, t ≠ c := by
      rw [ae_iff]; simp
    filter_upwards [hx a,hx b] with t hta htb
    by_cases h : t ∈ Icc a b
    · exact indicator_of_mem (show t ∈ Ioo a b from
        ⟨lt_of_le_of_ne h.1 (Ne.symm hta),lt_of_le_of_ne h.2 htb⟩) _
    · exact (indicator_of_notMem (fun hu => h (Ioo_subset_Icc_self hu)) _).trans (ho h).symm
  have hp' : ∀ t ∈ Ioo a b, 0 < g t := fun _ h => by simpa [g,h] using hp h
  have hl' : ConcaveOn ℝ (Ioo a b) (fun t => log (g t)) := by
    apply hl.congr
    intro t h
    simp [g,h]
  have hz' : ∫ t, t*g t = 0 :=
    (integral_congr_ae (hg.mono fun _ he => congrArg (_ * ·) he)).trans hz
  have h := mass_bound hab (hi.congr hg.symm) (fun _ h => indicator_of_notMem h f) hp' hl' hz'
  unfold tail at h
  rw [integral_congr_ae hg, integral_congr_ae (ae_restrict_of_ae (s := Ioi 0) hg)] at h
  have he := setIntegral_union (μ := volume) (s := Iic (0:ℝ)) (t := Ioi 0)
    (disjoint_left.mpr fun t h₁ h₂ => (not_lt_of_ge (show t ≤ 0 from h₁)) h₂)
    measurableSet_Ioi hi.integrableOn hi.integrableOn
  rw [Iic_union_Ioi, setIntegral_univ] at he
  apply (div_le_iff₀ hm).mpr
  linarith only [h, he]

theorem centeredLogConcaveDensity_leftHalfRatio_ofModeGeometry
    {a b : ℝ} {ρ : ℝ → ℝ}
    (hInteriorSupport : a < 0 ∧ 0 < b)
    (hρ_off : ∀ ⦃t : ℝ⦄, t ∉ Set.Icc a b → ρ t = 0)
    (hρ_pos : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo a b → 0 < ρ t)
    (hLogConcave : ConcaveOn ℝ (Set.Ioo a b) (fun t ↦ Real.log (ρ t)))
    (hMassPos : 0 < ∫ t, ρ t ∂volume)
    (hMomentZero : ∫ t, t * ρ t ∂volume = 0)
    (_hModeData :
      (∃ y0 ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, Real.log (ρ t) ≤ Real.log (ρ y0)) ∨
        ∃ c d x0 : ℝ,
          c ∈ Set.Ioo a b ∧
            d ∈ Set.Ioo a b ∧
              x0 ∈ Set.Icc c d ∧
                (∀ ⦃t : ℝ⦄, t ∈ Set.Icc c x0 →
                  0 ≤ slope (fun t ↦ Real.log (ρ t)) t x0) ∧
                  (∀ ⦃t : ℝ⦄, t ∈ Set.Icc x0 d →
                    slope (fun t ↦ Real.log (ρ t)) x0 t ≤ 0) ∧
                    ((c < d ∧ x0 = c ∧ Real.log (ρ d) < Real.log (ρ c)) ∨
                      (c < d ∧ x0 = d ∧ Real.log (ρ c) < Real.log (ρ d)))) :
    (∫ t in Set.Iic 0, ρ t ∂volume) / (∫ t, ρ t ∂volume) ≤ 1 - Real.exp (-1) := by
  exact ratio hInteriorSupport hρ_off hρ_pos hLogConcave hMassPos hMomentZero

end SliceProfile.Original
