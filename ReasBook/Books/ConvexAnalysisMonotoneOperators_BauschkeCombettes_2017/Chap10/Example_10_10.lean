/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap08.Example_8_22
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap08.Proposition_8_17
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap10.Definition_10_7
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap11.Definition_11_3

universe u

open ERealFunction

section Hilbert

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Helper for Example 10.10: on `[s, t]` a monotone integrand is at least its left value. -/
private theorem mul_le_integral_sub_integral {g : ℝ → ℝ} (hg : Monotone g) {s t : ℝ}
    (hst : s ≤ t) :
    g s * (t - s) ≤ (∫ r in (0 : ℝ)..t, g r) - ∫ r in (0 : ℝ)..s, g r := by
  rw [intervalIntegral.integral_interval_sub_left hg.intervalIntegrable hg.intervalIntegrable]
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hst
    intervalIntegrable_const hg.intervalIntegrable fun r hr ↦ hg hr.1
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h

/-- Helper for Example 10.10: on `[s, t]` a monotone integrand is at most its right value. -/
private theorem integral_sub_integral_le_mul {g : ℝ → ℝ} (hg : Monotone g) {s t : ℝ}
    (hst : s ≤ t) :
    (∫ r in (0 : ℝ)..t, g r) - (∫ r in (0 : ℝ)..s, g r) ≤ g t * (t - s) := by
  rw [intervalIntegral.integral_interval_sub_left hg.intervalIntegrable hg.intervalIntegrable]
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hst
    hg.intervalIntegrable intervalIntegrable_const fun r hr ↦ hg hr.2
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s)] at h

/-- Helper for Example 10.10: the convexity gap of the primitive of a monotone function is
bounded below by an increment of that function over a quarter of the interval. -/
private theorem exists_mul_increment_le_gap {g : ℝ → ℝ} (hg : Monotone g) {u v a b : ℝ}
    (huv : u ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ t ∈ Set.Icc u v, a * b * ((v - u) / 2 * (g (t + (v - u) / 4) - g t)) ≤
      a * (∫ r in (0 : ℝ)..u, g r) + b * (∫ r in (0 : ℝ)..v, g r) -
        ∫ r in (0 : ℝ)..(a * u + b * v), g r := by
  obtain ⟨s, hs⟩ : ∃ s, s = a * u + b * v := ⟨_, rfl⟩
  have hL : 0 ≤ v - u := sub_nonneg.2 huv
  have hsu : s - u = b * (v - u) := by rw [hs]; linear_combination u * hab
  have hvs : v - s = a * (v - u) := by rw [hs]; linear_combination (-v) * hab
  have haL := mul_nonneg ha hL
  have hbL := mul_nonneg hb hL
  have hgap : a * (∫ r in (0 : ℝ)..u, g r) + b * (∫ r in (0 : ℝ)..v, g r) -
      (∫ r in (0 : ℝ)..s, g r) =
      b * ((∫ r in (0 : ℝ)..v, g r) - ∫ r in (0 : ℝ)..s, g r) -
        a * ((∫ r in (0 : ℝ)..s, g r) - ∫ r in (0 : ℝ)..u, g r) := by
    linear_combination (∫ r in (0 : ℝ)..s, g r) * hab
  rw [← hs, hgap]
  rcases le_total b a with hba | hba
  · -- The interval `[s, v]` has at least half of the length: compare `g` at `s` and its midpoint.
    refine ⟨s, ⟨by linarith, by linarith⟩, ?_⟩
    have e1 := mul_le_integral_sub_integral hg (show s ≤ (s + v) / 2 by linarith)
    have e2 := mul_le_integral_sub_integral hg (show (s + v) / 2 ≤ v by linarith)
    have e3 := integral_sub_integral_le_mul hg (show u ≤ s by linarith)
    have e4 : g (s + (v - u) / 4) ≤ g ((s + v) / 2) := hg (by nlinarith)
    rw [show (s + v) / 2 - s = a * (v - u) / 2 by linarith] at e1
    rw [show v - (s + v) / 2 = a * (v - u) / 2 by linarith] at e2
    rw [hsu] at e3
    have k1 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hb
    have k2 := mul_le_mul_of_nonneg_left e3 ha
    have k3 := mul_le_mul_of_nonneg_left e4 (mul_nonneg (mul_nonneg ha hb) hL)
    linarith
  · -- The interval `[u, s]` has at least half of the length: compare `g` at its midpoint and `s`.
    refine ⟨(u + s) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have e1 := integral_sub_integral_le_mul hg (show (u + s) / 2 ≤ s by linarith)
    have e2 := integral_sub_integral_le_mul hg (show u ≤ (u + s) / 2 by linarith)
    have e3 := mul_le_integral_sub_integral hg (show s ≤ v by linarith)
    have e4 : g ((u + s) / 2 + (v - u) / 4) ≤ g s := hg (by nlinarith)
    rw [show s - (u + s) / 2 = b * (v - u) / 2 by linarith] at e1
    rw [show (u + s) / 2 - u = b * (v - u) / 2 by linarith] at e2
    rw [hvs] at e3
    have k1 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) ha
    have k2 := mul_le_mul_of_nonneg_left e3 hb
    have k3 := mul_le_mul_of_nonneg_left e4 (mul_nonneg (mul_nonneg ha hb) hL)
    linarith

/-- Helper for Example 10.10: the increments of a strictly increasing function over a fixed step
have a positive lower bound on a bounded interval. No continuity is needed: compare with the
finitely many increments on a grid of half the step. -/
private theorem exists_pos_le_increment {g : ℝ → ℝ} (hg : Monotone g)
    (hg' : StrictMonoOn g (Set.Ici 0)) (R : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc 0 R, c ≤ g (t + h) - g t := by
  have hh2 : 0 < h / 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (R / (h / 2))
  have hpos : ∀ k : ℕ, 0 < g ((k + 1) * (h / 2)) - g (k * (h / 2)) := fun k ↦
    sub_pos.2 (hg' (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity)) (by nlinarith))
  obtain ⟨k₀, -, hk₀⟩ := (Finset.range (n + 1)).exists_min_image
    (fun k : ℕ ↦ g ((k + 1) * (h / 2)) - g (k * (h / 2))) ⟨0, by simp⟩
  refine ⟨_, hpos k₀, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t / (h / 2) := div_nonneg ht.1 hh2.le
  have h1 : t ≤ ⌈t / (h / 2)⌉₊ * (h / 2) := (div_le_iff₀ hh2).1 (Nat.le_ceil _)
  have h2 : (⌈t / (h / 2)⌉₊ - 1 : ℝ) * (h / 2) < t :=
    (lt_div_iff₀ hh2).1 (by linarith [Nat.ceil_lt_add_one ht0])
  have hkn : ⌈t / (h / 2)⌉₊ ≤ n :=
    Nat.ceil_le.2 ((div_le_div_of_nonneg_right ht.2 hh2.le).trans hn)
  refine (hk₀ _ (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))).trans ?_
  exact sub_le_sub (hg (by linarith)) (hg h1)

omit [InnerProductSpace ℝ H] in
/-- Helper for Example 10.10: the norm of a convex combination is at most the convex combination
of the norms. -/
private theorem norm_combo_le [NormedSpace ℝ H] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : H) :
    ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Helper for Example 10.10: the exact defect between the convex combination of the norms and the
norm of the convex combination in an inner product space. -/
private theorem sq_combo_norm_sub_sq_norm_combo (x y : H) (a b : ℝ) :
    (a * ‖x‖ + b * ‖y‖) ^ 2 - ‖a • x + b • y‖ ^ 2 =
      a * b * (‖x - y‖ ^ 2 - (‖x‖ - ‖y‖) ^ 2) := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- Helper for Example 10.10: on a ball, the convexity gap of the radial primitive of a strictly
increasing function is at least a positive multiple of `a * b` for points at distance at
least `d`. -/
private theorem exists_pos_mul_le_radialIntegral_gap {φ : NNReal → NNReal} (hφ : StrictMono φ)
    (R : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ w : ℝ, 0 < w ∧ ∀ ⦃x y : H⦄, ‖x‖ ≤ R → ‖y‖ ≤ R → d ≤ ‖x - y‖ →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a * b * w ≤ a * (∫ t in (0 : ℝ)..‖x‖, (φ (Real.toNNReal t) : ℝ)) +
          b * (∫ t in (0 : ℝ)..‖y‖, (φ (Real.toNNReal t) : ℝ)) -
            ∫ t in (0 : ℝ)..‖a • x + b • y‖, (φ (Real.toNNReal t) : ℝ) := by
  obtain ⟨g, hgφ⟩ : ∃ g : ℝ → ℝ, g = fun t ↦ (φ (Real.toNNReal t) : ℝ) := ⟨_, rfl⟩
  have hg : Monotone g := fun s t hst ↦ by
    rw [hgφ]
    exact NNReal.coe_le_coe.2 (hφ.monotone (Real.toNNReal_le_toNNReal hst))
  have hg' : StrictMonoOn g (Set.Ici 0) := fun s hs t _ hst ↦ by
    rw [hgφ]
    exact NNReal.coe_lt_coe.2 (hφ ((Real.toNNReal_lt_toNNReal_iff_of_nonneg hs).2 hst))
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ by
    rw [hgφ]
    exact NNReal.coe_nonneg _
  have hd8 : 0 < d / 8 := by positivity
  have hgd : 0 < g (d / 8) :=
    (hg0 0).trans_lt (hg' (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hd8.le) hd8)
  have hR : 0 < max R 1 := lt_max_of_lt_right one_pos
  obtain ⟨c, hc, hinc⟩ := exists_pos_le_increment hg hg' (max R 1) hd8
  rw [← hgφ]
  refine ⟨min (3 / 16 * d ^ 2 / max R 1 * g (d / 8)) (d / 4 * c),
    lt_min (by positivity) (by positivity), fun x y hx hy hxy a b ha hb hab ↦ ?_⟩
  have hab' : 0 ≤ a * b := mul_nonneg ha hb
  have hx' : ‖x‖ ≤ max R 1 := hx.trans (le_max_left _ _)
  have hy' : ‖y‖ ≤ max R 1 := hy.trans (le_max_left _ _)
  have hid := sq_combo_norm_sub_sq_norm_combo x y a b
  have hms := norm_combo_le ha hb x y
  have hm0 : 0 ≤ ‖a • x + b • y‖ := norm_nonneg _
  -- The radial part of the gap, from the one-dimensional estimate.
  have hradial : ∃ t ∈ Set.Icc 0 (max R 1),
      a * b * (|‖x‖ - ‖y‖| / 2 * (g (t + |‖x‖ - ‖y‖| / 4) - g t)) ≤
        a * (∫ r in (0 : ℝ)..‖x‖, g r) + b * (∫ r in (0 : ℝ)..‖y‖, g r) -
          ∫ r in (0 : ℝ)..(a * ‖x‖ + b * ‖y‖), g r := by
    rcases le_total ‖x‖ ‖y‖ with hle | hle
    · obtain ⟨t, ht, hgap⟩ := exists_mul_increment_le_gap hg hle ha hb hab
      refine ⟨t, ⟨(norm_nonneg x).trans ht.1, ht.2.trans hy'⟩, ?_⟩
      rwa [abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
    · obtain ⟨t, ht, hgap⟩ := exists_mul_increment_le_gap hg hle hb ha (by rwa [add_comm])
      refine ⟨t, ⟨(norm_nonneg y).trans ht.1, ht.2.trans hx'⟩, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.2 hle)]
      rw [add_comm (b * ‖y‖)] at hgap
      linarith
  obtain ⟨t, ht, hradial⟩ := hradial
  -- The angular part of the gap.
  obtain ⟨m, hm⟩ : ∃ m, m = ‖a • x + b • y‖ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = a * ‖x‖ + b * ‖y‖ := ⟨_, rfl⟩
  rw [← hm, ← hs] at hid hms
  rw [← hm] at hm0 ⊢
  rw [← hs] at hradial
  have hangular : g ((m + s) / 2) * ((s - m) / 2) ≤
      (∫ r in (0 : ℝ)..s, g r) - ∫ r in (0 : ℝ)..m, g r := by
    have e1 := mul_le_integral_sub_integral hg (show m ≤ (m + s) / 2 by linarith)
    have e2 := mul_le_integral_sub_integral hg (show (m + s) / 2 ≤ s by linarith)
    have e3 : 0 ≤ g m * ((m + s) / 2 - m) := mul_nonneg (hg0 m) (by linarith)
    rw [show s - (m + s) / 2 = (s - m) / 2 by ring] at e2
    linarith
  have hδ0 : 0 ≤ |‖x‖ - ‖y‖| := abs_nonneg _
  rcases le_total |‖x‖ - ‖y‖| (‖x - y‖ / 2) with hδ | hδ
  · -- The norms are close, so the segment is far from radial and `m` is well below `s`.
    have hrad0 : 0 ≤ a * b * (|‖x‖ - ‖y‖| / 2 * (g (t + |‖x‖ - ‖y‖| / 4) - g t)) :=
      mul_nonneg hab' (mul_nonneg (by positivity) (sub_nonneg.2 (hg (by linarith))))
    have hsR : s ≤ max R 1 := by
      rw [hs]
      calc a * ‖x‖ + b * ‖y‖ ≤ a * max R 1 + b * max R 1 := by gcongr
        _ = max R 1 := by rw [← add_mul, hab, one_mul]
    have hs4 : d / 4 ≤ s := by
      have hsum : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      have h1 : d / 4 ≤ ‖x‖ := by linarith [neg_abs_le (‖x‖ - ‖y‖)]
      have h2 : d / 4 ≤ ‖y‖ := by linarith [le_abs_self (‖x‖ - ‖y‖)]
      rw [hs]
      calc d / 4 = a * (d / 4) + b * (d / 4) := by rw [← add_mul, hab, one_mul]
        _ ≤ a * ‖x‖ + b * ‖y‖ := by gcongr
    have hsq : (‖x‖ - ‖y‖) ^ 2 ≤ (‖x - y‖ / 2) ^ 2 := by
      rw [← sq_abs (‖x‖ - ‖y‖)]
      gcongr
    have hdsq : d ^ 2 ≤ ‖x - y‖ ^ 2 := by gcongr
    have hdiff : a * b * (3 / 4 * d ^ 2) ≤ (s - m) * (2 * max R 1) := by
      calc a * b * (3 / 4 * d ^ 2) ≤ a * b * (‖x - y‖ ^ 2 - (‖x‖ - ‖y‖) ^ 2) := by
            gcongr
            nlinarith
        _ = (s - m) * (s + m) := by rw [← hid]; ring
        _ ≤ (s - m) * (2 * max R 1) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hhalf : a * b * (3 / 16 * d ^ 2 / max R 1) ≤ (s - m) / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hR]
      linarith
    have hgs : g (d / 8) ≤ g ((m + s) / 2) := hg (by linarith)
    calc a * b * min (3 / 16 * d ^ 2 / max R 1 * g (d / 8)) (d / 4 * c) ≤
          a * b * (3 / 16 * d ^ 2 / max R 1 * g (d / 8)) := by gcongr; exact min_le_left _ _
      _ = g (d / 8) * (a * b * (3 / 16 * d ^ 2 / max R 1)) := by ring
      _ ≤ g ((m + s) / 2) * ((s - m) / 2) := by
          refine mul_le_mul hgs hhalf (by positivity) (hg0 _)
      _ ≤ _ := by linarith
  · -- The norms are far apart, so the radial part already gives the bound.
    have hang0 : 0 ≤ g ((m + s) / 2) * ((s - m) / 2) := mul_nonneg (hg0 _) (by linarith)
    have hstep : c ≤ g (t + |‖x‖ - ‖y‖| / 4) - g t :=
      (hinc t ht).trans (sub_le_sub_right (hg (by linarith)) _)
    calc a * b * min (3 / 16 * d ^ 2 / max R 1 * g (d / 8)) (d / 4 * c) ≤
          a * b * (d / 4 * c) := by gcongr; exact min_le_right _ _
      _ ≤ a * b * (|‖x‖ - ‖y‖| / 2 * (g (t + |‖x‖ - ‖y‖| / 4) - g t)) := by
          refine mul_le_mul_of_nonneg_left ?_ hab'
          exact mul_le_mul (by linarith) hstep hc.le (by positivity)
      _ ≤ _ := by linarith

/-- Helper for Example 10.10: powers of the norm with exponent `p > 1` are radial primitives. -/
private theorem exists_pos_mul_le_norm_rpow_gap {C : Set H} {p : ℝ}
    (hC : Bornology.IsBounded C) (hp : 1 < p) {d : ℝ} (hd : 0 < d) :
    ∃ w : ℝ, 0 < w ∧ ∀ ⦃x : H⦄, x ∈ C → ∀ ⦃y : H⦄, y ∈ C → d ≤ ‖x - y‖ →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a * b * w ≤ a * ‖x‖ ^ p + b * ‖y‖ ^ p - ‖a • x + b • y‖ ^ p := by
  have hp0 : 0 < p := one_pos.trans hp
  -- The integrand is `t ↦ p * t ^ (p - 1)`.
  have hmono : StrictMono fun t : NNReal ↦ Real.toNNReal p * t ^ (p - 1) := fun s t hst ↦
    mul_lt_mul_of_pos_left (NNReal.rpow_lt_rpow hst (sub_pos.2 hp)) (Real.toNNReal_pos.2 hp0)
  have hint : ∀ r : ℝ, 0 ≤ r →
      ∫ t in (0 : ℝ)..r, ((Real.toNNReal p * Real.toNNReal t ^ (p - 1) : NNReal) : ℝ) =
        r ^ p := by
    intro r hr
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ ((Real.toNNReal p * Real.toNNReal t ^ (p - 1) : NNReal) : ℝ))
        (fun t : ℝ ↦ p * t ^ (p - 1)) (Set.uIcc 0 r) := fun t ht ↦ by
      rw [Set.uIcc_of_le hr] at ht
      change ((Real.toNNReal p * Real.toNNReal t ^ (p - 1) : NNReal) : ℝ) = p * t ^ (p - 1)
      rw [NNReal.coe_mul, NNReal.coe_rpow, Real.coe_toNNReal _ hp0.le, Real.coe_toNNReal _ ht.1]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hp0.ne', sub_zero,
      mul_div_cancel₀ _ hp0.ne']
  obtain ⟨R, hR⟩ := hC.exists_norm_le
  obtain ⟨w, hw, hgap⟩ := exists_pos_mul_le_radialIntegral_gap (H := H) hmono R hd
  refine ⟨w, hw, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := hgap (hR x hx) (hR y hy) hxy ha hb hab
  rwa [hint _ (norm_nonneg _), hint _ (norm_nonneg _), hint _ (norm_nonneg _)] at h

/-- Helper for Example 10.10: a positive lower bound for the convexity gap at every distance
gives a modulus of uniform convexity. -/
private theorem exists_uniformConvexOn_of_forall_exists_pos {C : Set H} {F : H → ℝ}
    (hC : Convex ℝ C)
    (h : ∀ d : ℝ, 0 < d → ∃ w : ℝ, 0 < w ∧ ∀ ⦃x : H⦄, x ∈ C → ∀ ⦃y : H⦄, y ∈ C → d ≤ ‖x - y‖ →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a * b * w ≤ a * F x + b * F y - F (a • x + b • y)) :
    ∃ ψ : ℝ → ℝ, (∀ ⦃r : ℝ⦄, r ≠ 0 → 0 < ψ r) ∧ UniformConvexOn C ψ F := by
  classical
  choose! w hw hgap using h
  refine ⟨fun r ↦ if r = 0 then 0 else w |r|, fun r hr ↦ ?_, hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · beta_reduce
    rw [if_neg hr]
    exact hw _ (abs_pos.2 hr)
  · beta_reduce
    by_cases hxy : ‖x - y‖ = 0
    · obtain rfl : x = y := sub_eq_zero.1 (norm_eq_zero.1 hxy)
      rw [if_pos hxy, ← add_smul, ← add_smul, hab, one_smul, one_smul, mul_zero, sub_zero]
    · have h := hgap _ (abs_pos.2 hxy) hx hy (abs_norm _).le ha hb hab
      rw [if_neg hxy, smul_eq_mul, smul_eq_mul]
      linarith

/-- Helper for Example 10.10: the same lower bounds give a modulus in the sense of
Definition 10.7 for the function constrained to `C`. -/
private theorem exists_uniformlyConvex_add_indicator_of_forall_exists_pos {C : Set H} {F : H → ℝ}
    (hCne : C.Nonempty) (hC : Convex ℝ C)
    (h : ∀ d : ℝ, 0 < d → ∃ w : ℝ, 0 < w ∧ ∀ ⦃x : H⦄, x ∈ C → ∀ ⦃y : H⦄, y ∈ C → d ≤ ‖x - y‖ →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        a * b * w ≤ a * F x + b * F y - F (a • x + b • y)) :
    ∃ φ : NNReal → EReal, UniformlyConvex (pointwiseAdd (Function.toEReal F) (ι[C])) φ := by
  classical
  choose! w hw hgap using h
  have hval : ∀ x ∈ C, (pointwiseAdd (Function.toEReal F) (ι[C]) x : EReal) = (F x : EReal) :=
    fun x hx ↦ by simp [hx]
  have hdom : effectiveDomain (pointwiseAdd (Function.toEReal F) (ι[C])) = C := by
    ext x
    rw [mem_effectiveDomain_iff]
    by_cases hx : x ∈ C
    · rw [hval x hx]
      exact iff_of_true (EReal.coe_lt_top _) hx
    · refine iff_of_false ?_ hx
      simp [hx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  -- The modulus at `r` is the supremum of the bounds at all distances up to `r`.
  let W : NNReal → ℝ := fun d ↦ if d = 0 then 0 else w d
  have hW0 : W 0 = 0 := if_pos rfl
  have hWpos : ∀ d : NNReal, d ≠ 0 → 0 < W d := fun d hd ↦ by
    simp only [W, if_neg hd]
    exact hw _ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hd))
  refine ⟨fun r ↦ ⨆ d : {d : NNReal // d ≤ r}, (W d : EReal), ?_⟩
  rw [UniformlyConvex, hdom]
  refine ⟨hCne, hdom.ge, fun r r' hr ↦ iSup_mono' fun d ↦ ⟨⟨d, d.2.trans hr⟩, le_rfl⟩, fun r ↦ ?_,
    fun x hx y hy α hα0 hα1 ↦ ?_⟩
  · constructor
    · intro hr
      by_contra hne
      beta_reduce at hr
      have hle : (W r : EReal) ≤ ⨆ d : {d : NNReal // d ≤ r}, (W d : EReal) :=
        le_iSup (fun d : {d : NNReal // d ≤ r} ↦ (W d : EReal)) ⟨r, le_rfl⟩
      rw [hr] at hle
      exact (hWpos r hne).not_ge (EReal.coe_nonpos.1 hle)
    · rintro rfl
      refine le_antisymm (iSup_le fun d ↦ ?_) ?_
      · rw [nonpos_iff_eq_zero.1 d.2, hW0, EReal.coe_zero]
      · refine le_iSup_of_le ⟨0, le_rfl⟩ ?_
        change (0 : EReal) ≤ (W 0 : EReal)
        rw [hW0, EReal.coe_zero]
  · have hα : 0 < α * (1 - α) := mul_pos hα0 (sub_pos.2 hα1)
    have hxy : α • x + (1 - α) • y ∈ C := hC hx hy hα0.le (sub_nonneg.2 hα1.le) (by ring)
    obtain ⟨G, hG⟩ : ∃ G : ℝ, G = α * F x + (1 - α) * F y - F (α • x + (1 - α) • y) := ⟨_, rfl⟩
    have hjensen :
        jensenGap (pointwiseAdd (Function.toEReal F) (ι[C])) α x y = (G : EReal) := by
      rw [jensenGap, hval x hx, hval y hy, hval _ hxy, hG]
      norm_cast
    have hbound : (⨆ d : {d : NNReal // d ≤ ‖x - y‖₊}, (W d : EReal)) ≤
        ((G / (α * (1 - α)) : ℝ) : EReal) := by
      refine iSup_le fun d ↦ EReal.coe_le_coe_iff.2 ?_
      rw [le_div_iff₀ hα, mul_comm]
      by_cases hd : (d : NNReal) = 0
      · -- At distance `0` this is convexity of `F` on `C`.
        rw [hd, hW0, mul_zero, hG]
        by_cases hne : ‖x - y‖ = 0
        · obtain rfl : x = y := sub_eq_zero.1 (norm_eq_zero.1 hne)
          rw [← add_smul, add_sub_cancel, one_smul]
          linarith
        · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
          exact (mul_pos hα (hw _ hpos)).le.trans
            (hgap _ hpos hx hy le_rfl hα0.le (sub_nonneg.2 hα1.le) (by ring))
      · simp only [W, if_neg hd]
        rw [hG]
        exact hgap _ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hd)) hx hy (NNReal.coe_le_coe.2 d.2)
          hα0.le (sub_nonneg.2 hα1.le) (by ring)
    rw [hjensen]
    calc ((α * (1 - α) : ℝ) : EReal) * ⨆ d : {d : NNReal // d ≤ ‖x - y‖₊}, (W d : EReal) ≤
          ((α * (1 - α) : ℝ) : EReal) * ((G / (α * (1 - α)) : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left hbound (EReal.coe_nonneg.2 hα.le)
      _ = (G : EReal) := by rw [← EReal.coe_mul, mul_div_cancel₀ _ hα.ne']

section RadialIntegral

variable (φ : NNReal → NNReal)

local notation "radialPrimitive" =>
  fun x : H ↦ ∫ t in 0..‖x‖, (φ (Real.toNNReal t) : ℝ)

/-- Example 10.10 (1): if `φ : ℝ≥0 → ℝ≥0` is strictly increasing and `C` is a nonempty bounded
convex subset of `H`, then the radial primitive
`x ↦ ∫ t in 0..‖x‖, (φ (Real.toNNReal t) : ℝ)` is uniformly convex on `C`. The monotonicity has to
be strict: for constant `φ` the primitive is a multiple of the norm, which is linear on
segments of a ray through the origin. -/
theorem exists_uniformConvexOn_radialIntegral_of_strictMono
    (C : Set H) (hφ_mono : StrictMono φ)
    (_hC_nonempty : C.Nonempty) (hC_bounded : Bornology.IsBounded C) (hC_convex : Convex ℝ C) :
    ∃ ψ : ℝ → ℝ,
      (∀ ⦃r : ℝ⦄, r ≠ 0 → 0 < ψ r) ∧ UniformConvexOn C ψ radialPrimitive := by
  obtain ⟨R, hR⟩ := hC_bounded.exists_norm_le
  refine exists_uniformConvexOn_of_forall_exists_pos hC_convex fun d hd ↦ ?_
  obtain ⟨w, hw, hgap⟩ := exists_pos_mul_le_radialIntegral_gap (H := H) hφ_mono R hd
  exact ⟨w, hw, fun x hx y hy ↦ hgap (hR x hx) (hR y hy)⟩

end RadialIntegral

section NormRpow

variable (C : Set H) (p : ℝ)

local notation "normRpow" => fun x : H ↦ ‖x‖ ^ p
local notation "normRpowEReal" => Function.toEReal (fun x : H ↦ ‖x‖ ^ p)
local notation "constrainedNormRpow" => pointwiseAdd normRpowEReal (ι[C])

/-- Example 10.10 (2): if `p ∈ ]1,+∞[` and `C` is a nonempty bounded convex subset of `H`, then
the constrained function `‖·‖ ^ p + ι_C` is uniformly convex. -/
theorem exists_uniformlyConvex_norm_rpow_add_indicator_on_nonempty_bounded_convex
    (hC_nonempty : C.Nonempty) (hC_bounded : Bornology.IsBounded C)
    (hC_convex : Convex ℝ C) (hp : 1 < p) :
    ∃ φ : NNReal → EReal, UniformlyConvex constrainedNormRpow φ :=
  exists_uniformlyConvex_add_indicator_of_forall_exists_pos hC_nonempty hC_convex
    fun _ hd ↦ exists_pos_mul_le_norm_rpow_gap hC_bounded hp hd

/-- Canonical bridge for clause (2): the constrained uniform-convexity formulation yields the
standard `UniformConvexOn` statement for `x ↦ ‖x‖ ^ p` on bounded convex `C`. -/
theorem exists_uniformConvexOn_norm_rpow_on_bounded_convex
    (hC_bounded : Bornology.IsBounded C)
    (hC_convex : Convex ℝ C) (hp : 1 < p) :
    ∃ ψ : ℝ → ℝ, (∀ ⦃r : ℝ⦄, r ≠ 0 → 0 < ψ r) ∧ UniformConvexOn C ψ normRpow :=
  exists_uniformConvexOn_of_forall_exists_pos hC_convex
    fun _ hd ↦ exists_pos_mul_le_norm_rpow_gap hC_bounded hp hd

end NormRpow

end Hilbert
