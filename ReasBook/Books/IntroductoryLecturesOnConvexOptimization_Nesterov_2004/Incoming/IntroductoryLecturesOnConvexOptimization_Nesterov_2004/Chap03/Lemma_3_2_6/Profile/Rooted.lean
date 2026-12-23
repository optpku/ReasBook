/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import ReasLib.Analysis.Convex.Volume.Grunbaum

/-! # The rooted Brunn–Minkowski estimate for bounded convex fibres

The original auxiliary assertion omitted nonemptiness. We first show
the failure with an empty fibre, then deduce the nonempty version from
the multiplicative inequality by rescaling the two interiors.
-/

noncomputable section
namespace SliceProfile.Original

open MeasureTheory Set
open scoped Pointwise ENNReal

theorem not_sliceFiber_rooted_volume_brunn_minkowski_sumset_fin :
    ¬ (∀ {n : ℕ} (_hn : 2 ≤ n) {A B : Set (Fin (n - 1) → ℝ)} {a b : ℝ}
    (_ha : 0 < a) (_hb : 0 < b) (_hab : a + b = 1)
    (_hA_bounded : Bornology.IsBounded A) (_hB_bounded : Bornology.IsBounded B)
    (_hA_convex : Convex ℝ A) (_hB_convex : Convex ℝ B),
    a * (volume A).toReal ^ (((n - 1 : ℕ)⁻¹ : ℝ)) +
        b * (volume B).toReal ^ (((n - 1 : ℕ)⁻¹ : ℝ)) ≤
      (volume (a • A + b • B)).toReal ^ (((n - 1 : ℕ)⁻¹ : ℝ))) := by
  intro h
  let A : Set (Fin 1 → ℝ) := Metric.ball 0 1
  have hb : Bornology.IsBounded A := Metric.isBounded_ball
  have hp : 0 < volume.real A :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Fin 1 → ℝ) (by norm_num : (0:ℝ) < 1)).ne'
      hb.measure_lt_top.ne
  have hc := h (n := 2) (A := A) (B := ∅) (a := 1/2) (b := 1/2)
    (by decide) (by norm_num) (by norm_num) (by norm_num) hb Bornology.isBounded_empty
    (convex_ball _ _) convex_empty
  norm_num [Measure.real_def] at hc hp
  linarith

variable {m : ℕ} {A B : Set (Fin m → ℝ)} {a b : ℝ}

def root (A : Set (Fin m → ℝ)) : ℝ := volume.real A ^ ((m : ℝ)⁻¹)

lemma root_nonneg (A : Set (Fin m → ℝ)) : 0 ≤ root A :=
  Real.rpow_nonneg measureReal_nonneg _

lemma root_pow (hm : m ≠ 0) (A : Set (Fin m → ℝ)) :
    root A ^ m = volume.real A := Real.rpow_inv_natCast_pow measureReal_nonneg hm

lemma bounded_smul (h : Bornology.IsBounded A) (d : ℝ) :
    Bornology.IsBounded (d • A) := by
  have hc := h.isCompact_closure.image (continuous_const_smul d)
  exact hc.isBounded.subset (image_mono subset_closure)

lemma volume_scale (ha : 0 ≤ a) (A : Set (Fin m → ℝ)) :
    volume.real (a • A) = a^m * volume.real A := by
  rw [Measure.real_def, Measure.addHaar_smul_of_nonneg volume ha,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Module.finrank_pi,
    Fintype.card_fin, Measure.real_def]

lemma left_bound (hm : m ≠ 0) (ha : 0 < a)
    (hB : B.Nonempty) (h : Bornology.IsBounded (a • A + b • B)) :
    a * root A ≤ root (a • A + b • B) := by
  obtain ⟨y,hy⟩ := hB
  have ht : a • A ⊆ (fun x => x + b • y) ⁻¹' (a • A + b • B) :=
    fun x hx => mem_add.mpr ⟨x,hx,b • y,mem_smul_set.mpr ⟨y,hy,rfl⟩,rfl⟩
  have hv : volume (a • A) ≤ volume (a • A + b • B) :=
    (measure_mono ht).trans_eq (measure_preimage_add_right _ _ _)
  apply le_of_pow_le_pow_left₀ hm (root_nonneg _)
  rw [mul_pow, root_pow hm, root_pow hm, ← volume_scale ha.le]
  exact ENNReal.toReal_mono h.measure_lt_top.ne hv

lemma normalize (hm : m ≠ 0) (hA : Convex ℝ A) (hr : 0 < root A)
    {r : ℝ} (hp : 0 < r) :
    volume.real ((r / root A) • interior A) = r ^ m := by
  rw [volume_scale (by positivity),
      measureReal_congr (interior_ae_eq_of_null_frontier (hA.addHaar_frontier volume)),
      div_pow, ← root_pow hm A, div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]

lemma nonempty_bound (hm : m ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hAc : Convex ℝ A) (hBc : Convex ℝ B) (h1 : A.Nonempty) (h2 : B.Nonempty) :
    a * root A + b * root B ≤ root (a • A + b • B) := by
  have h := (bounded_smul hA a).add (bounded_smul hB b)
  rcases (root_nonneg B).eq_or_lt with h0 | hs
  · rw [← h0, mul_zero, add_zero]
    exact left_bound hm ha h2 h
  rcases (root_nonneg A).eq_or_lt with h0 | hr
  · rw [← h0, mul_zero, zero_add, add_comm (a • A)]
    exact left_bound hm hb h1 (by rwa [add_comm])
  let r := a * root A + b * root B
  have hp : 0 < r := by unfold r; positivity
  let u := a * root A / r
  let v := b * root B / r
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have huv : u + v = 1 := by unfold u v; rw [← add_div]; exact div_self hp.ne'
  have hu' : u * (r / root A) = a := by unfold u; field_simp
  have hv' : v * (r / root B) = b := by unfold v; field_simp
  have hsum := BrunnMinkowski.open_bound
    (isOpen_interior.smul₀ (show r / root A ≠ 0 by positivity))
    (isOpen_interior.smul₀ (show r / root B ≠ 0 by positivity))
    (bounded_smul (hA.subset interior_subset) _).measure_lt_top.ne
    (bounded_smul (hB.subset interior_subset) _).measure_lt_top.ne
    hu hv huv (C := a • A + b • B) h.measure_lt_top.ne (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [smul_smul, smul_smul, hu', hv']
      exact mem_add.mpr ⟨_, mem_smul_set.mpr ⟨x,interior_subset hx,rfl⟩,
        _,mem_smul_set.mpr ⟨y,interior_subset hy,rfl⟩,rfl⟩)
  rw [normalize hm hAc hr hp, normalize hm hBc hs hp, ← Real.rpow_add (by positivity), huv,
    Real.rpow_one] at hsum
  apply le_of_pow_le_pow_left₀ hm (root_nonneg _)
  rw [root_pow hm]
  exact hsum

/-- The corrected, rooted version keeps the dimension, exponent and
coefficients of the archived lemma. -/
theorem sliceFiber_rooted_volume_brunn_minkowski_sumset_fin
    {n : ℕ} (hn : 2 ≤ n) {A B : Set (Fin (n - 1) → ℝ)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (_hab : a + b = 1)
    (hA_bounded : Bornology.IsBounded A) (hB_bounded : Bornology.IsBounded B)
    (hA_convex : Convex ℝ A) (hB_convex : Convex ℝ B)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    a * (volume A).toReal ^ (((n - 1 : ℕ)⁻¹ : ℝ)) +
        b * (volume B).toReal ^ (((n - 1 : ℕ)⁻¹ : ℝ)) ≤
      (volume (a • A + b • B)).toReal ^ (((n - 1 : ℕ)⁻¹ : ℝ)) := by
  exact nonempty_bound (by omega : n - 1 ≠ 0) ha hb hA_bounded hB_bounded
    hA_convex hB_convex hA hB

end SliceProfile.Original
