/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_1
import ReasLib.Optimization.LineSearch.HarmonicDecrease
import ReasLib.Optimization.LineSearch.SublevelDecrease

/-!
# Stationary subsequences of the unrestarted Fletcher–Reeves algorithm

The existence conclusion in Theorem 4.3.1 can be proved by a harmonic
sum argument, without any boundedness or convergence of the directions.
Only a Lipschitz bound on the initial sublevel is used in the drop estimate.
The stronger conclusion for *every* accumulation point uses a separate
hypothesis on the directions in Theorem_4_3_1.
-/

open Filter Topology

namespace FletcherReevesMethod

variable {n : ℕ} {f : ConjugateGradientPoint n → ℝ}
  (A : FletcherReevesMethod (ConjugateGradientPoint n) f)

local notation "K" => lowerLevelSetOn Set.univ f A.x0

/-- No restart, global smoothness, convex sublevel, or angle bound is required. -/
theorem gradient_cluster_zero (hb : Bornology.IsBounded K)
    (hf : ∀ y ∈ closure K, ContDiffAt ℝ 1 f y)
    {L : NNReal} (hl : LipschitzOnWith L (gradient f) K)
    (hn : ∀ k, A.g k ≠ 0) :
    MapClusterPt 0 atTop (fun k => ‖A.g k‖) := by
  let c := (L : ℝ) + 1
  have hc : 0 < c := by unfold c; positivity
  have hK : IsClosed {y | f y ≤ f A.x0} := by
    have he : {y | f y ≤ f A.x0} = {y | y ∈ closure K ∧ f y ≤ f A.x0} := by
      ext y
      exact ⟨fun h => ⟨subset_closure ⟨Set.mem_univ _, h⟩,h⟩, fun h => h.2⟩
    rw [he]
    exact isClosed_closure.isClosed_le
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt) continuousOn_const
  let r (k : ℕ) := 2 * c * ‖A.d k‖^2 / ‖A.g k‖^4
  have gp (k : ℕ) : 0 < ‖A.g k‖ := norm_pos_iff.mpr (hn k)
  refine LineSearch.clusterPt_zero_of_harmonic_decrease (F := fun k => f (A.x k))
    (r := r) (fun k => norm_nonneg _) ?_ ?_ ?_
  · refine (fletcherReevesObjective_bddBelow_image_lowerLevelSet A hb hf).mono ?_
    rintro _ ⟨k,rfl⟩
    exact ⟨A.x k, A.x_mem_lowerLevelSetOn_univ k, rfl⟩
  · intro k
    have hx := A.x_mem_lowerLevelSetOn_univ k
    have hi : inner ℝ (gradient f (A.x k)) (A.d k) = -‖A.g k‖^2 := by
      rw [A.gradient_eq, fletcherReevesInnerGradientDirection_eq_negSq A k (hn k)]
    have hneg : inner ℝ (gradient f (A.x k)) (A.d k) < 0 := by
      rw [hi]; exact neg_neg_of_pos (pow_pos (gp k) _)
    have hd : A.d k ≠ 0 := by
      intro he
      simp [he] at hneg
    have h := (LineSearch.sublevel_trial_decrease hK hx.2
      (fun y hy => (hf y (subset_closure ⟨Set.mem_univ _,hy⟩)).differentiableAt (by norm_num))
      hc (fun t _ ht => by
        have he := hl.norm_sub_le
          (show A.x k + t • A.d k ∈ K from ⟨Set.mem_univ _,ht⟩) hx
        rw [add_sub_cancel_left] at he
        exact he.trans (mul_le_mul_of_nonneg_right (by unfold c; linarith) (norm_nonneg _)))
      hneg).2
    rw [hi, neg_neg, ← pow_mul, show (2:ℕ)*2 = 4 by rfl] at h
    have hq := h.trans (sub_le_sub_left
      (fletcherReevesExactLineSearch_le_trial A (hn k)
        (show 0 ≤ ‖A.g k‖^2 / (c * ‖A.d k‖^2) by positivity)) _)
    have hg := gp k
    refine ⟨le_trans (by positivity) hq, ?_⟩
    have ht := (div_le_iff₀ (by positivity : 0 < 2 * (c * ‖A.d k‖^2))).mp hq
    unfold r
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  · intro ε hε
    refine ⟨2 * c / ε^2, fun k hk => ?_⟩
    have hg := gp k
    have hg' := gp (k+1)
    change ε ≤ ‖A.g (k+1)‖ at hk
    calc
      _ = r k + 2 * c / ‖A.g (k+1)‖^2 := by
        unfold r
        rw [fletcherReeves_directionNormRecurrence A (hn k) (hn (k+1)),
          A.beta_eq k (hn k) (hn (k+1))]
        unfold fletcherReevesCoefficient
        field_simp
        ring
      _ ≤ _ := add_le_add_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hε.le hk 2)) _

/-- The existence clause of 4.3.1 with Lipschitz continuous gradients on
the sublevel. The finite run is interpreted by its stationary continuation. -/
theorem exists_stationaryAccumulationPoint (hb : Bornology.IsBounded K)
    (hf : ∀ y ∈ closure K, ContDiffAt ℝ 1 f y)
    {L : NNReal} (hl : LipschitzOnWith L (gradient f) K) :
    ∃ y ∈ K, ∃ φ, IsConvergentSubsequence A.x y φ ∧ IsStationaryPoint f y := by
  have hmem (y) (hy : y ∈ closure K) : y ∈ K := by
    refine ⟨Set.mem_univ _, ?_⟩
    haveI : (𝓝[K] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
    exact le_of_tendsto ((hf y hy).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := K))) (eventually_mem_nhdsWithin.mono fun _ h => h.2)
  by_cases ht : ∃ k, A.terminatedAt k
  · obtain ⟨k,hk⟩ := ht
    obtain ⟨y,hy,φ,hφ⟩ := fletcherReeves_hasLimitPoint A hb
    exact ⟨y,hmem y hy,φ,hφ,fletcherReeves_limitPoint_stationary_of_terminatedAt A y φ hφ hk⟩
  push Not at ht
  obtain ⟨φ,hφ,hg⟩ := (A.gradient_cluster_zero hb hf hl ht).tendsto_subseq
  obtain ⟨y,hy,ψ,hψ,hx⟩ := hb.isCompact_closure.tendsto_subseq
    (fun i => subset_closure (A.x_mem_lowerLevelSetOn_univ (φ i)))
  have hsub : IsConvergentSubsequence A.x y (φ ∘ ψ) := ⟨hφ.comp hψ,hx⟩
  refine ⟨y,hmem y hy,φ ∘ ψ,hsub, fletcherReeves_limitPoint_stationary_of_contDiffAt
    A y (φ ∘ ψ) (hf _ hy) hsub ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, A.gradient_eq] using hg.comp hψ.tendsto_atTop

end FletcherReevesMethod
