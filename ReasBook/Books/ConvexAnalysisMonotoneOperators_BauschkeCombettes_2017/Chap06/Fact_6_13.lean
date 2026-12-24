/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Proposition_6_12

open Set Topology
open scoped Pointwise

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Helper for Fact 6.13: let `K` be a closed convex subset of the unit ball with `0 ∈ K`. If the
closure of `L '' K` contains the ball of radius `r` around `0`, then `L '' K` contains the ball of
radius `r / 2`. -/
private theorem ball_subset_image_of_ball_subset_closure_image
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {K : Set E}
    (hK_closed : IsClosed K) (hK_convex : Convex ℝ K) (hK_zero : (0 : E) ∈ K)
    (hK_ball : K ⊆ Metric.closedBall 0 1) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : F) r ⊆ closure (L '' K)) :
    Metric.ball (0 : F) (r / 2) ⊆ L '' K := by
  -- Every point of the ball is approximated by an image, with an error below `r / 2`.
  have happrox : ∀ y ∈ Metric.ball (0 : F) r, ∃ k ∈ K, ‖y - L k‖ < r / 2 := by
    intro y hy
    obtain ⟨_, ⟨k, hk, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 (hball hy) (r / 2) (half_pos hr)
    exact ⟨k, hk, by rwa [dist_eq_norm] at hdist⟩
  choose! k hkK hk using happrox
  intro y hy
  -- Iterate: the doubled error is again a point of the ball.
  let z : ℕ → F := fun n ↦ Nat.rec ((2 : ℝ) • y) (fun _ w ↦ (2 : ℝ) • (w - L (k w))) n
  have hz_succ : ∀ n, z (n + 1) = (2 : ℝ) • (z n - L (k (z n))) := fun _ ↦ rfl
  have hz : ∀ n, z n ∈ Metric.ball (0 : F) r := by
    intro n
    induction n with
    | zero =>
      rw [mem_ball_zero_iff] at hy ⊢
      change ‖(2 : ℝ) • y‖ < r
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith
    | succ n ih =>
      rw [mem_ball_zero_iff, hz_succ, norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith [hk _ ih]
  let s : ℕ → E := fun n ↦ (1 / 2 : ℝ) ^ (n + 1) • k (z n)
  -- The partial sums are convex combinations of points of `K`, including `0`.
  have hpartial : ∀ n j, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) • k (z (j + i)) ∈ K := by
    intro n
    induction n with
    | zero => exact fun _ ↦ by simpa using hK_zero
    | succ n ih =>
      intro j
      have hsplit : ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) • k (z (j + i)) =
          (1 / 2 : ℝ) • (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) • k (z (j + 1 + i))) +
            (1 / 2 : ℝ) • k (z j) := by
        rw [Finset.sum_range_succ', Finset.smul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, ← pow_succ', add_right_comm j 1 i, add_assoc j i 1]
        · simp
      rw [hsplit]
      exact hK_convex (ih (j + 1)) (hkK _ (hz j)) (by norm_num) (by norm_num) (by norm_num)
  have hnorm : ∀ n, ‖s n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have hkn : ‖k (z n)‖ ≤ 1 := mem_closedBall_zero_iff.1 (hK_ball (hkK _ (hz n)))
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hkn
  have hsummable : Summable s := by
    refine Summable.of_norm_bounded ?_ hnorm
    simpa only [pow_succ] using (summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_right (1 / 2 : ℝ)
  have hlim := hsummable.hasSum.tendsto_sum_nat
  refine ⟨∑' n, s n, hK_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_), ?_⟩
  · simpa only [s, zero_add] using hpartial n 0
  -- The images of the partial sums differ from `y` by a multiple of the current error.
  have himage : ∀ n, L (∑ i ∈ Finset.range n, s i) = y - (1 / 2 : ℝ) ^ (n + 1) • z n := by
    intro n
    induction n with
    | zero =>
      change L (∑ i ∈ Finset.range 0, s i) = y - (1 / 2 : ℝ) ^ (0 + 1) • (2 : ℝ) • y
      rw [Finset.sum_range_zero, map_zero, zero_add, pow_one, smul_smul]
      norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, map_smul, hz_succ, smul_smul]
      have hpow : (1 / 2 : ℝ) ^ (n + 1 + 1) * 2 = (1 / 2 : ℝ) ^ (n + 1) := by
        rw [pow_succ (1 / 2 : ℝ) (n + 1)]
        ring
      rw [hpow, smul_sub]
      abel
  have herror : Filter.Tendsto (fun n ↦ y - (1 / 2 : ℝ) ^ (n + 1) • z n) Filter.atTop (𝓝 y) := by
    have hzero : Filter.Tendsto (fun n ↦ (1 / 2 : ℝ) ^ (n + 1) • z n) Filter.atTop (𝓝 0) := by
      have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * r) Filter.atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1)).mul_const r
      refine squeeze_zero_norm (fun n ↦ ?_) hpow
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 (hz n)).le (by positivity)
    simpa using tendsto_const_nhds.sub hzero
  refine tendsto_nhds_unique ((L.continuous.tendsto _).comp hlim) ?_
  exact herror.congr fun n ↦ (himage n).symm

-- Proof sketch: the cited external corollary says that a surjective continuous linear image of a
-- closed convex set in a Hilbert space has interior equal to core.  Apply it to the closed convex
-- product `C ×ˢ D` under the continuous linear map `(x, y) ↦ x - y`.
/-- External dependency for Fact 6.13, corresponding to Corollary 13.2 of the cited source: a
surjective continuous linear image of a closed convex subset of a Hilbert space has interior equal
to core. -/
theorem interior_image_eq_core_image_of_isClosed_of_convex_of_surjective
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (hL : Function.Surjective L) {C : Set E}
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) :
    interior (L '' C) = Set.core (L '' C) := by
  have himage_convex : Convex ℝ (L '' C) := hC_convex.linear_image L.toLinearMap
  refine Set.Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_
  · rwa [← interior_eq_core_of_convex himage_convex (Or.inl ⟨y, hy⟩)]
  rw [Set.mem_core_iff_of_convex himage_convex] at hy
  obtain ⟨x₀, hx₀, rfl⟩ : y ∈ L '' C := by
    obtain ⟨ε, hε, hseg⟩ := hy 0
    simpa using hseg 0 ⟨le_rfl, hε.le⟩
  -- Translate `x₀` to the origin and cut with the unit ball.
  let K : Set E := (fun k ↦ x₀ + k) ⁻¹' C ∩ Metric.closedBall 0 1
  have hK_closed : IsClosed K :=
    (hC_closed.preimage (continuous_const_add x₀)).inter Metric.isClosed_closedBall
  have hK_convex : Convex ℝ K :=
    (hC_convex.translate_preimage_right x₀).inter (convex_closedBall 0 1)
  have hK_zero : (0 : E) ∈ K := ⟨by simpa using hx₀, by simp⟩
  -- The image of `K` still absorbs every direction, so its closure is a neighborhood of `0`.
  have hclosure_convex : Convex ℝ (closure (L '' K)) :=
    (hK_convex.linear_image L.toLinearMap).closure
  have hcore : (0 : F) ∈ Set.core (closure (L '' K)) := by
    rw [Set.mem_core_iff_of_convex hclosure_convex]
    intro v
    obtain ⟨ε, hε, hseg⟩ := hy v
    obtain ⟨c, hc, hcv⟩ := hseg ε ⟨hε.le, le_rfl⟩
    have hLk : L (c - x₀) = ε • v := by rw [map_sub, hcv, add_sub_cancel_left]
    have hN : 0 < 1 + ‖c - x₀‖ := by positivity
    refine ⟨ε / (1 + ‖c - x₀‖), div_pos hε hN, fun t ht ↦ subset_closure ?_⟩
    have hs0 : 0 ≤ t / ε := div_nonneg ht.1 hε.le
    have hs : t / ε * (1 + ‖c - x₀‖) ≤ 1 := by
      have h := (le_div_iff₀ hN).1 ht.2
      rw [div_mul_eq_mul_div, div_le_one hε]
      exact h
    have hs1 : t / ε ≤ 1 := by nlinarith [mul_nonneg hs0 (norm_nonneg (c - x₀))]
    refine ⟨(t / ε) • (c - x₀), ⟨?_, ?_⟩, ?_⟩
    · have hmem := hC_convex hx₀ hc (sub_nonneg.2 hs1) hs0 (sub_add_cancel 1 (t / ε))
      have hpt : (1 - t / ε) • x₀ + (t / ε) • c = x₀ + (t / ε) • (c - x₀) := by module
      rwa [hpt] at hmem
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
      nlinarith
    · rw [map_smul, hLk, smul_smul, div_mul_cancel₀ _ hε.ne', zero_add]
  rw [← interior_eq_core_of_convex hclosure_convex (Or.inr (Or.inl isClosed_closure))] at hcore
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hcore)
  have hsub := ball_subset_image_of_ball_subset_closure_image L hK_closed hK_convex hK_zero
    Set.inter_subset_right hr hball
  -- Translate back.
  refine mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨r / 2, half_pos hr, fun w hw ↦ ?_⟩)
  obtain ⟨k, hk, hkw⟩ := hsub (show w - L x₀ ∈ Metric.ball (0 : F) (r / 2) by
    rwa [mem_ball_zero_iff, ← dist_eq_norm])
  exact ⟨x₀ + k, hk.1, by rw [map_add, hkw, add_sub_cancel]⟩

/-- Fact 6.13: for closed convex subsets `C` and `D` of a real Hilbert space, the interior of the
difference set `C - D` coincides with its core. -/
theorem interior_sub_eq_core_sub_of_isClosed_of_convex {C D : Set H} (hC_closed : IsClosed C)
    (hD_closed : IsClosed D) (hC_convex : Convex ℝ C) (hD_convex : Convex ℝ D) :
    interior (C - D) = Set.core (C - D) := by
  let L : H × H →L[ℝ] H := (ContinuousLinearMap.fst ℝ H H) - (ContinuousLinearMap.snd ℝ H H)
  have hL_surj : Function.Surjective L := by
    intro z
    refine ⟨(z, 0), ?_⟩
    simp [L]
  have hprod_closed : IsClosed (C ×ˢ D : Set (H × H)) := hC_closed.prod hD_closed
  have hprod_convex : Convex ℝ (C ×ˢ D : Set (H × H)) := hC_convex.prod hD_convex
  have himage : L '' (C ×ˢ D : Set (H × H)) = C - D := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact Set.mem_sub.mpr ⟨p.1, hp.1, p.2, hp.2, by simp [L]⟩
    · intro hz
      rcases Set.mem_sub.mp hz with ⟨c, hc, d, hd, hz_eq⟩
      refine ⟨(c, d), ⟨hc, hd⟩, ?_⟩
      simpa [L] using hz_eq
  simpa [himage] using
    (interior_image_eq_core_image_of_isClosed_of_convex_of_surjective
      (L := L) hL_surj hprod_closed hprod_convex)
