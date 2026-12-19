/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import ReasLib.Analysis.Convex.Volume.Grunbaum

/-! # A supporting exponential for the tail of a log-concave density

Choose the unique exponential with the same height at zero and the same
right-hand mass. Comparing logarithms at three points determines which
of the two densities dominates on each side of a crossing.
-/

noncomputable section
namespace SliceProfile.Original

open Real Set MeasureTheory Filter

variable {a b : ℝ} {f : ℝ → ℝ}

def tail (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Ioi x, f y

lemma tail_pos (hi : Integrable f)
    (ho : ∀ t, t ∉ Ioo a b → f t = 0)
    (hp : ∀ t ∈ Ioo a b, 0 < f t)
    {x : ℝ} (hx : x ∈ Ioo a b) : 0 < tail f x := by
  have hn : 0 ≤ f := by
    intro t
    by_cases h : t ∈ Ioo a b
    · exact (hp t h).le
    · exact (ho t h).ge
  apply (integral_pos_iff_support_of_nonneg hn hi.integrableOn).2
  have hsub : Ioo x b ⊆ Function.support f := by
    intro t ht
    exact (hp t ⟨hx.1.trans ht.1, ht.2⟩).ne'
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
    Real.volume_Ioo, ENNReal.ofReal_pos]
  exact sub_pos.mpr hx.2

lemma between {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (ho : ∀ t, t ∉ Ioo a b → f t = 0)
    (hp : ∀ t ∈ Ioo a b, 0 < f t)
    (hl : ConcaveOn ℝ (Ioo a b) (fun t => log (f t)))
    {c k : ℝ} (hc : 0 < c) (hx : c * exp (k*x) ≤ f x)
    (hz : c * exp (k*z) < f z) :
    c * exp (k*y) < f y := by
  have hx' : x ∈ Ioo a b := by
    by_contra h
    exact (mul_pos hc (exp_pos _)).not_ge (hx.trans_eq (ho x h))
  have hz' : z ∈ Ioo a b := by
    by_contra h
    exact (mul_pos hc (exp_pos _)).not_ge (hz.le.trans_eq (ho z h))
  have hy' : y ∈ Ioo a b := ⟨hx'.1.trans hxy,hyz.trans hz'.2⟩
  let u := (z-y)/(z-x)
  let v := (y-x)/(z-x)
  have hd : 0 < z-x := sub_pos.mpr (hxy.trans hyz)
  have hu : 0 < u := div_pos (sub_pos.mpr hyz) hd
  have hv : 0 < v := div_pos (sub_pos.mpr hxy) hd
  have huv : u+v = 1 := by unfold u v; field_simp; ring
  have he : u*x+v*z = y := by unfold u v; field_simp; ring
  have h := hl.2 hx' hz' hu.le hv.le huv
  simp only [smul_eq_mul,he] at h
  apply (Real.log_lt_log_iff (by positivity) (hp y hy')).mp
  apply lt_of_lt_of_le _ h
  have hx₁ := Real.log_le_log (by positivity) hx
  have hz₁ := Real.log_lt_log (by positivity) hz
  rw [Real.log_mul hc.ne' (exp_pos _).ne', Real.log_exp] at hx₁ hz₁ ⊢
  apply lt_of_eq_of_lt _ (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx₁ hu.le)
    (mul_lt_mul_of_pos_left hz₁ hv))
  linear_combination -log c * huv - k * he

lemma split_tail {x y : ℝ} (hxy : x ≤ y) (hi : IntegrableOn f (Ioi x)) :
    tail f x = (∫ t in Ioc x y, f t) + tail f y := by
  unfold tail
  rw [← setIntegral_union (by
    exact disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hxy)),
    Ioc_union_Ioi_eq_Ioi hxy]

/-- The exponential lies above the right-tail mass at every point. -/
theorem exp_support (hab : (0:ℝ) ∈ Ioo a b) (hi : Integrable f)
    (ho : ∀ t, t ∉ Ioo a b → f t = 0)
    (hp : ∀ t ∈ Ioo a b, 0 < f t)
    (hl : ConcaveOn ℝ (Ioo a b) (fun t => log (f t))) :
    ∃ k : ℝ, ∀ x, tail f x ≤ tail f 0 * exp (k*x) := by
  let c := f 0
  have hc : 0 < c := hp _ hab
  have ht := tail_pos hi ho hp hab
  let k := -(c / tail f 0)
  have hk : k < 0 := neg_neg_of_pos (div_pos hc ht)
  let g (t : ℝ) := c * exp (k*t)
  have hg (x : ℝ) : IntegrableOn g (Ioi x) := (integrableOn_exp_mul_Ioi hk x).const_mul c
  have he (x : ℝ) : tail g x = tail f 0 * exp (k*x) := by
    unfold tail g
    rw [integral_const_mul, integral_exp_mul_Ioi hk]
    change c * (-exp (k*x) / (-(c / tail f 0))) = tail f 0 * exp (k*x)
    field_simp
  have he₀ : tail g 0 = tail f 0 := by simpa using he 0
  have hcross : ∃ z > 0, g z < f z := by
    by_contra! h
    have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] (g - f) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact sub_nonneg.mpr (h t ht)
    have hs : Ioo b (b+1) ⊆ Function.support (g-f) := by
      intro t htb
      have hf := ho t (fun h' => (not_lt_of_ge htb.1.le) h'.2)
      change g t - f t ≠ 0
      rw [hf, sub_zero]
      exact (mul_pos hc (exp_pos _)).ne'
    have hv : 0 < ∫ t in Ioi (0:ℝ), (g-f) t := by
      apply (integral_pos_iff_support_of_nonneg_ae hn ((hg 0).integrable.sub hi.integrableOn)).2
      apply lt_of_lt_of_le _ (measure_mono hs)
      have hu : Ioo b (b+1) ⊆ Ioi (0 : ℝ) := fun _ hx => hab.2.trans hx.1
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hu, Real.volume_Ioo,
        ENNReal.ofReal_pos]
      linarith
    simp only [Pi.sub_apply] at hv
    rw [integral_sub (hg 0) hi.integrableOn] at hv
    exact he₀.not_gt (sub_pos.mp hv)
  obtain ⟨z,hz,hfz⟩ := hcross
  have heq : g 0 = f 0 := by simp [g,c]
  have hneg (u : ℝ) (hu : u ≤ 0) : f u ≤ g u := by
    rcases hu.eq_or_lt with rfl | hlt
    · exact heq.ge
    by_contra! h
    exact heq.not_lt (between hlt hz ho hp hl hc h.le hfz)
  refine ⟨k, fun x => ?_⟩
  rw [← he x]
  rcases le_total x 0 with h | h
  · rw [split_tail h hi.integrableOn, split_tail h (hg x), he₀]
    exact add_le_add_left (setIntegral_mono_on hi.integrableOn
      ((hg x).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc (fun _ h' => hneg _ h'.2)) _
  rcases h.eq_or_lt with rfl | hpos
  · exact he₀.ge
  by_cases hx : f x ≤ g x
  · refine setIntegral_mono_on hi.integrableOn (hg x) measurableSet_Ioi ?_
    intro y hy
    by_contra! hu
    exact hx.not_gt (between hpos (show x < y from hy) ho hp hl hc heq.le hu)
  have h' : (∫ t in Ioc 0 x, g t) ≤ ∫ t in Ioc 0 x, f t := by
    refine setIntegral_mono_on ((hg 0).mono_set Ioc_subset_Ioi_self)
      hi.integrableOn measurableSet_Ioc ?_
    intro t ht
    rcases ht.2.eq_or_lt with rfl | htx
    · exact (not_le.mp hx).le
    exact (between ht.1 htx ho hp hl hc heq.le (not_le.mp hx)).le
  linarith only [h', he₀, split_tail h hi.integrableOn, split_tail h (hg 0)]

end SliceProfile.Original
