/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Volume.Grunbaum

noncomputable section

open MeasureTheory

/-- Helper for Lemma 3.2.6: a convex body with positive Lebesgue volume cannot be trapped in a
proper affine subspace, so its interior is nonempty. -/
private lemma convex_nonemptyInterior_of_volume_ne_zero
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_convex : Convex ℝ U) (hU_pos : volume U ≠ 0) :
    (interior U).Nonempty := by
  by_contra hU_empty
  have hSpan_ne_top : affineSpan ℝ U ≠ ⊤ := by
    -- A convex set has nonempty interior exactly when its affine span fills the ambient space.
    intro hSpan_top
    apply hU_empty
    rw [hU_convex.interior_nonempty_iff_affineSpan_eq_top]
    exact hSpan_top
  have hSpan_null :
      volume (affineSpan ℝ U : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
    -- Proper affine subspaces have zero Lebesgue volume in finite-dimensional Euclidean space.
    simpa using
      (Measure.addHaar_affineSubspace volume (affineSpan ℝ U) hSpan_ne_top)
  have hU_null : volume U = 0 :=
    measure_mono_null (subset_affineSpan ℝ U) hSpan_null
  exact hU_pos hU_null

/-- Helper for Lemma 3.2.6: if a convex set contains an open ball around `x`, then every midpoint
between a point of that ball and a point of the set stays in the set, so the whole midpoint ball
is contained in the convex set. -/
private lemma midpointBall_subset_of_convex_mem_ball
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU_convex : Convex ℝ U)
    {x y : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hy : y ∈ U) (hball : Metric.ball x r ⊆ U) :
    Metric.ball (midpoint ℝ x y) (r / 2) ⊆ U := by
  intro w hw
  let z : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • w - y
  have hz_mid : midpoint ℝ z y = w := by
    -- Rebuild `w` as the midpoint of `y` and the reflected point `z`.
    ext i
    simp [z, midpoint_eq_smul_add]
  have hz_ball : z ∈ Metric.ball x r := by
    -- The reflected point `z` lies in the original radius-`r` ball around `x`.
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    have hz_sub :
        z - x = (2 : ℝ) • (w - midpoint ℝ x y) := by
      ext i
      simp [z, midpoint_eq_smul_add]
      ring
    rw [hz_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  -- Apply convexity to the midpoint of the interior-ball point `z` and the ambient point `y`.
  rw [← hz_mid]
  exact hU_convex.midpoint_mem (hball hz_ball) hy

/-- Helper for Profile: balls of the same radius have the same Lebesgue volume, by translating one
center to the other. -/
private lemma volume_ball_eq_of_same_radius
    {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    volume (Metric.ball x r) = volume (Metric.ball y r) := by
  let c : EuclideanSpace ℝ (Fin n) := y - x
  have hmap :
      (Measure.map (fun z : EuclideanSpace ℝ (Fin n) ↦ z + c) volume) (Metric.ball y r) =
        volume (Metric.ball y r) := by
    -- Translate the ambient measure by the center difference once and evaluate it on the target
    -- ball.
    simpa [c] using
      congrArg
        (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ (Metric.ball y r))
        (map_add_right_eq_self volume c)
  have hpre :
      (fun z : EuclideanSpace ℝ (Fin n) ↦ z + c) ⁻¹' Metric.ball y r =
        Metric.ball x r := by
    -- Translating the target ball back by `c = y - x` recovers the source ball.
    ext z
    change ‖(z + c) - y‖ < r ↔ ‖z - x‖ < r
    have hshift : (z + c) - y = z - x := by
      dsimp [c]
      abel
    rw [hshift]
  calc
    volume (Metric.ball x r)
        = volume ((fun z : EuclideanSpace ℝ (Fin n) ↦ z + c) ⁻¹' Metric.ball y r) := by
            rw [hpre]
    _ = (Measure.map (fun z : EuclideanSpace ℝ (Fin n) ↦ z + c) volume) (Metric.ball y r) := by
          symm
          exact
            Measure.map_apply (μ := volume)
              (f := fun z : EuclideanSpace ℝ (Fin n) ↦ z + c)
              (by fun_prop) measurableSet_ball
    _ = volume (Metric.ball y r) := hmap

/-- Helper for Lemma 3.2.6: a convex body of finite positive volume is bounded. -/
private lemma convexFiniteVolume_isBounded
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_convex : Convex ℝ U) (hU_finite : volume U ≠ ⊤) (hU_pos : volume U ≠ 0) :
    Bornology.IsBounded U := by
  by_contra hU_unbounded
  obtain ⟨x, hxInterior⟩ :=
    convex_nonemptyInterior_of_volume_ne_zero hU_convex hU_pos
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.ball x r ⊆ U := by
    exact Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxInterior)
  have hOutside : ∀ R : ℝ, ∃ y, y ∈ U ∧ R < dist x y := by
    rw [Metric.isBounded_iff_subset_closedBall x] at hU_unbounded
    intro R
    have hNotSubset : ¬ U ⊆ Metric.closedBall x R := by
      intro hSubset
      exact hU_unbounded ⟨R, hSubset⟩
    rw [Set.not_subset] at hNotSubset
    rcases hNotSubset with ⟨y, hyU, hyOutside⟩
    refine ⟨y, hyU, ?_⟩
    have hyFar : ¬ dist x y ≤ R := by
      simpa [Metric.mem_closedBall, dist_comm] using hyOutside
    exact lt_of_not_ge hyFar
  choose farPoint hfar_mem hfar_dist using hOutside
  let seq : ℕ → EuclideanSpace ℝ (Fin n) :=
    Nat.rec (farPoint 0) (fun _ yn ↦ farPoint (dist x yn + 2 * r))
  have hseq_mem : ∀ n, seq n ∈ U := by
    intro n
    induction n with
    | zero =>
        -- The recursion starts from a point of `U`.
        simpa [seq] using hfar_mem 0
    | succ n ih =>
        -- Each recursive far point is chosen inside `U`.
        simpa [seq] using hfar_mem (dist x (seq n) + 2 * r)
  have hseq_step : ∀ n, dist x (seq n) + 2 * r < dist x (seq (n + 1)) := by
    intro n
    -- Each new far point is chosen at least `2r` farther from `x` than the previous one.
    simpa [seq] using hfar_dist (dist x (seq n) + 2 * r)
  have hseq_pair_separated : ∀ {m n : ℕ}, m < n → 2 * r < dist (seq m) (seq n) := by
    intro m n hmn
    have hgap₁ : dist x (seq m) + 2 * r < dist x (seq (m + 1)) :=
      hseq_step m
    have hgap₂ : dist x (seq (m + 1)) ≤ dist x (seq n) := by
      have hmn' : m + 1 ≤ n := Nat.succ_le_of_lt hmn
      refine Nat.le_induction ?_ ?_ n hmn'
      · exact le_rfl
      · intro k hk ih
        exact
          le_trans ih <|
            le_of_lt <|
              lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (hseq_step k)
    have hgap : dist x (seq m) + 2 * r < dist x (seq n) :=
      lt_of_lt_of_le hgap₁ hgap₂
    have htri : dist x (seq n) ≤ dist x (seq m) + dist (seq m) (seq n) := by
      simpa [dist_comm] using dist_triangle_right x (seq n) (seq m)
    linarith
  let midCenter : ℕ → EuclideanSpace ℝ (Fin n) := fun n ↦ midpoint ℝ x (seq n)
  have hmid_subset : ∀ n, Metric.ball (midCenter n) (r / 2) ⊆ U := by
    intro n
    -- Each far witness creates a fixed-radius midpoint ball inside `U`.
    exact midpointBall_subset_of_convex_mem_ball hU_convex (hseq_mem n) hball
  have hmid_disjoint_of_lt :
      ∀ {m n : ℕ}, m < n →
        Disjoint (Metric.ball (midCenter m) (r / 2)) (Metric.ball (midCenter n) (r / 2)) := by
    intro m n hlt
    have hdist_seq : 2 * r < dist (seq m) (seq n) :=
      hseq_pair_separated hlt
    have hdist_mid :
        dist (midCenter m) (midCenter n) = dist (seq m) (seq n) / 2 := by
      -- Midpoints on the same segment halve the distance between the endpoints.
      rw [show midCenter m = midpoint ℝ x (seq m) by rfl,
        show midCenter n = midpoint ℝ x (seq n) by rfl]
      rw [dist_eq_norm]
      have hsub :
          midpoint ℝ x (seq m) - midpoint ℝ x (seq n) = (1 / 2 : ℝ) • (seq m - seq n) := by
        simpa [vsub_eq_sub, one_div, invOf_eq_inv] using
          (midpoint_vsub_midpoint_same_left (R := ℝ) x (seq m) (seq n))
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm, div_eq_mul_inv]
      ring
    refine Set.disjoint_left.mpr ?_
    intro z hzM hzN
    have hzM' : dist (midCenter m) z < r / 2 := by
      simpa [Metric.mem_ball, dist_comm] using hzM
    have hzN' : dist (midCenter n) z < r / 2 := by
      simpa [Metric.mem_ball, dist_comm] using hzN
    have hclose : dist (midCenter m) (midCenter n) < r := by
      -- Any point lying in both balls would force the centers to be too close.
      have htri :
          dist (midCenter m) (midCenter n) ≤
            dist (midCenter m) z + dist (midCenter n) z := by
        simpa [dist_comm] using dist_triangle_right (midCenter m) (midCenter n) z
      linarith
    have hfar : r < dist (midCenter m) (midCenter n) := by
      -- But the recursive separation makes the midpoint centers farther apart than `r`.
      rw [hdist_mid]
      linarith
    linarith
  have hmid_disjoint :
      Pairwise fun m n : ℕ =>
        Disjoint (Metric.ball (midCenter m) (r / 2)) (Metric.ball (midCenter n) (r / 2)) := by
    intro m n hmn
    rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
    · exact hmid_disjoint_of_lt hlt
    · exact (hmid_disjoint_of_lt hgt).symm
  have hUnion_subset : (⋃ n : ℕ, Metric.ball (midCenter n) (r / 2)) ⊆ U := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨n, hzn⟩
    exact hmid_subset n hzn
  have hBall_ne_zero : volume (Metric.ball x (r / 2)) ≠ 0 := by
    -- Euclidean balls of positive radius have positive volume.
    exact (Metric.measure_ball_pos volume x (half_pos hr)).ne'
  have hUnion_top :
      volume (⋃ n : ℕ, Metric.ball (midCenter n) (r / 2)) = ⊤ := by
    calc
      volume (⋃ n : ℕ, Metric.ball (midCenter n) (r / 2))
          = ∑' n : ℕ, volume (Metric.ball (midCenter n) (r / 2)) := by
              rw [MeasureTheory.measure_iUnion hmid_disjoint fun _ ↦ measurableSet_ball]
      _ = ∑' _n : ℕ, volume (Metric.ball x (r / 2)) := by
            refine tsum_congr fun n ↦ ?_
            exact volume_ball_eq_of_same_radius (midCenter n) x (r / 2)
      _ = ⊤ := by
            simpa using ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hBall_ne_zero
  have hUnion_le : volume (⋃ n : ℕ, Metric.ball (midCenter n) (r / 2)) ≤ volume U :=
    measure_mono hUnion_subset
  -- The infinite disjoint union of positive-volume midpoint balls contradicts finite ambient
  -- volume.
  exact hU_finite (top_unique (hUnion_top ▸ hUnion_le))

/-- The pushforward estimate used in Lemma 3.2.6. The dimension restriction
is retained for callers, though the upper-tail proof also works in dimension one. -/
theorem firstCoordinatePushforward_leftHalfRatio_le_one_sub_exp_neg_one
    {n : ℕ} (hn : 2 ≤ n) (i0 : Fin n) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hU_convex : Convex ℝ U) (hU_finite : volume U ≠ ⊤) (hU_pos : volume U ≠ 0)
    (hU_center : (⨍ u in U, u) = 0) :
    let μ : Measure ℝ := (volume.restrict U).map (fun u ↦ u.ofLp i0)
    (μ (Set.Iic 0)).toReal / (μ Set.univ).toReal ≤ 1 - Real.exp (-1) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i0
  have hL : L ≠ 0 := by
    intro h
    have he := DFunLike.congr_fun h (EuclideanSpace.single i0 (1 : ℝ))
    change (EuclideanSpace.single i0 (1 : ℝ)) i0 = 0 at he
    simp at he
  have hlower := Grunbaum.volume_lower hU_convex
    (convexFiniteVolume_isBounded hU_convex hU_finite hU_pos) hU_pos hL
    (by rw [hU_center, map_zero])
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict U
  haveI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hU_finite
  have hsum := measureReal_add_measureReal_compl (μ := ν)
    (measurableSet_le L.continuous.measurable (measurable_const (a := (0 : ℝ))))
  have hc : {x | L x ≤ 0}ᶜ = {x | 0 < L x} := by ext; simp
  rw [hc] at hsum
  have hu : ν.real Set.univ = volume.real U := by
    rw [measureReal_def, Measure.restrict_apply_univ, measureReal_def]
  rw [hu] at hsum
  have hv : 0 < volume.real U := ENNReal.toReal_pos hU_pos hU_finite
  change ((ν.map L) (Set.Iic 0)).toReal / ((ν.map L) Set.univ).toReal ≤ _
  rw [Measure.map_apply L.continuous.measurable measurableSet_Iic,
    Measure.map_apply L.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
  change ν.real {x | L x ≤ 0} / ν.real Set.univ ≤ _
  rw [hu, div_le_iff₀ hv]
  change volume.real U * Real.exp (-1) ≤ ν.real {x | 0 < L x} at hlower
  linarith only [hsum, hlower]
