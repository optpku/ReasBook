/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace NumberField

open Filter MeasureTheory Asymptotics Topology
open scoped Nat

noncomputable section

private def zmStep (g : ℕ → ℝ) : ℝ → ℂ :=
  Set.indicator (Set.Ioi (1 : ℝ)) (fun t => (g ⌊t⌋₊ : ℂ))

set_option maxHeartbeats 1600000 in
private lemma zmStep_locallyIntegrable (g : ℕ → ℝ) :
    LocallyIntegrableOn (zmStep g) (Set.Ioi 0) := by
  have hg : Measurable (fun n : ℕ => (g n : ℂ)) :=
    measurable_of_countable _
  have hfloor : Monotone (fun t : ℝ => ⌊t⌋₊) := by
    intro x y hxy
    exact Nat.floor_mono hxy
  have hm : Measurable (zmStep g) := by
    exact (hg.comp hfloor.measurable).indicator measurableSet_Ioi
  intro x hx
  let K := Set.Icc (x - 1) (x + 1)
  let N := ⌊x + 1⌋₊
  let C : ℝ := ∑ n ∈ Finset.range (N + 1), ‖(g n : ℂ)‖
  have hK : K ∈ 𝓝[Set.Ioi (0 : ℝ)] x := by
    apply mem_nhdsWithin_of_mem_nhds
    exact Icc_mem_nhds (by linarith) (by linarith)
  refine ⟨K, hK, ?_⟩
  have hC : IntegrableOn (fun _ : ℝ => C) K := by
    exact integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  refine hC.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have htN : ⌊t⌋₊ ≤ N := Nat.floor_mono ht.2
  have hmem : ⌊t⌋₊ ∈ Finset.range (N + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le htN)
  have hbound : ‖(g ⌊t⌋₊ : ℂ)‖ ≤ C := by
    exact Finset.single_le_sum (f := fun n => ‖(g n : ℂ)‖)
      (fun _ _ => norm_nonneg _) hmem
  by_cases ht1 : t ∈ Set.Ioi (1 : ℝ)
  · simpa only [zmStep, Set.indicator_of_mem ht1] using hbound
  · simp only [zmStep, Set.indicator_of_notMem ht1, norm_zero]
    exact (norm_nonneg _).trans hbound

set_option maxHeartbeats 1600000 in
private lemma zmStep_isBigO_atTop (g : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hg : g =O[atTop] (fun n : ℕ => (n : ℝ) ^ r)) :
    zmStep g =O[atTop] (fun t : ℝ => t ^ r) := by
  have hfloor : (fun t : ℝ => g ⌊t⌋₊) =O[atTop]
      (fun t : ℝ => t ^ r) := by
    exact (hg.comp_tendsto tendsto_nat_floor_atTop).trans
      (isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0))
  refine IsBigO.trans ?_ hfloor
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht' : t ∈ Set.Ioi (1 : ℝ) := ht
  simp [zmStep, Set.indicator_of_mem ht', Complex.norm_real]

set_option maxHeartbeats 1600000 in
private lemma zmStep_isBigO_zero (g : ℕ → ℝ) (r : ℝ) :
    zmStep g =O[𝓝[>] 0] (fun t : ℝ => t ^ r) := by
  refine IsBigO.of_bound 1 ?_
  have h : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [h] with t ht
  have ht' : t ∉ Set.Ioi (1 : ℝ) :=
    not_lt_of_ge (le_of_lt (show t < 1 from ht))
  simp only [zmStep, Set.indicator_of_notMem ht', norm_zero, one_mul]
  exact norm_nonneg _

set_option maxHeartbeats 1600000 in
private lemma zmStep_mellin_differentiableAt (g : ℕ → ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (hg : g =O[atTop] (fun n : ℕ => (n : ℝ) ^ r))
    {s : ℂ} (hs : r < s.re) :
    DifferentiableAt ℂ (mellin (zmStep g)) (-s) := by
  refine mellin_differentiableAt_of_isBigO_rpow
    (a := -r) (b := (-s).re - 1)
    (zmStep_locallyIntegrable g) ?_ ?_ ?_ ?_
  · simpa only [neg_neg] using zmStep_isBigO_atTop g hr hg
  · simpa only [Complex.neg_re, neg_lt_neg_iff] using hs
  · exact zmStep_isBigO_zero g _
  · linarith

set_option maxHeartbeats 1600000 in
private lemma zmStep_mellin_convergent (g : ℕ → ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (hg : g =O[atTop] (fun n : ℕ => (n : ℝ) ^ r))
    {s : ℂ} (hs : r < s.re) :
    MellinConvergent (zmStep g) (-s) := by
  refine mellinConvergent_of_isBigO_rpow
    (a := -r) (b := (-s).re - 1)
    (zmStep_locallyIntegrable g) ?_ ?_ ?_ ?_
  · simpa only [neg_neg] using zmStep_isBigO_atTop g hr hg
  · simpa only [Complex.neg_re, neg_lt_neg_iff] using hs
  · exact zmStep_isBigO_zero g _
  · linarith

private def zmKernel (g : ℕ → ℝ) (s : ℂ) (t : ℝ) : ℂ :=
  (g ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))

private lemma zmStep_kernel_eq (g : ℕ → ℝ) (s : ℂ) :
    (fun t : ℝ => (t : ℂ) ^ (-s - 1) • zmStep g t) =
      Set.indicator (Set.Ioi (1 : ℝ)) (zmKernel g s) := by
  funext t
  have hexp : -s - 1 = -(s + 1) := by ring
  by_cases ht : t ∈ Set.Ioi (1 : ℝ)
  · simp only [zmStep, zmKernel, Set.indicator_of_mem ht,
      smul_eq_mul, hexp]
    exact mul_comm _ _
  · simp [zmStep, Set.indicator_of_notMem ht]

private lemma zmStep_mellin_eq (g : ℕ → ℝ) (s : ℂ) :
    mellin (zmStep g) (-s) =
      ∫ t in Set.Ioi (1 : ℝ), zmKernel g s t := by
  unfold mellin
  rw [zmStep_kernel_eq, setIntegral_indicator measurableSet_Ioi]
  have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 := by
    intro t ht
    exact lt_trans zero_lt_one (show 1 < t from ht)
  rw [Set.inter_eq_self_of_subset_right hsub]

set_option maxHeartbeats 1600000 in
private lemma zmKernel_integrable (g : ℕ → ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (hg : g =O[atTop] (fun n : ℕ => (n : ℝ) ^ r))
    {s : ℂ} (hs : r < s.re) :
    IntegrableOn (zmKernel g s) (Set.Ioi 1) := by
  have h := zmStep_mellin_convergent g hr hg hs
  change IntegrableOn
    (fun t : ℝ => (t : ℂ) ^ (-s - 1) • zmStep g t)
    (Set.Ioi 0) at h
  rw [zmStep_kernel_eq] at h
  have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 := by
    intro t ht
    exact lt_trans zero_lt_one (show 1 < t from ht)
  have h' := h.mono_set hsub
  apply h'.congr_fun _ measurableSet_Ioi
  intro t ht
  exact Set.indicator_of_mem ht _

private def zmSum (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, f k

private def zmCount (n : ℕ) : ℝ := (n : ℝ)

private lemma zmSum_one (n : ℕ) :
    zmSum (fun _ => 1) n = zmCount n := by
  simp [zmSum, zmCount, Nat.card_Icc]

private lemma zmCount_isBigO :
    zmCount =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  unfold zmCount
  simpa only [Real.rpow_one] using
    (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)

private lemma zm_LSeries_eq_integral (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n)
    (hmain : zmSum f =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)))
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (f n : ℂ)) s =
      s * ∫ t in Set.Ioi (1 : ℝ), zmKernel (zmSum f) s t := by
  have h := LSeries_eq_mul_integral_of_nonneg f
    (r := (1 : ℝ)) zero_le_one hs hmain hf
  simpa only [zmKernel, zmSum, Complex.ofReal_sum] using h

set_option maxHeartbeats 1600000 in
private lemma zm_zeta_eq_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      s * ∫ t in Set.Ioi (1 : ℝ), zmKernel zmCount s t := by
  have hsum : zmSum (fun _ => 1) = zmCount :=
    funext zmSum_one
  have hmain : zmSum (fun _ => 1) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    rw [hsum]
    exact zmCount_isBigO
  have h := zm_LSeries_eq_integral (fun _ => 1)
    (fun _ => zero_le_one) hmain hs
  rw [hsum] at h
  rw [← LSeries_one_eq_riemannZeta hs]
  simpa only [Complex.ofReal_one] using! h

private lemma zmKernel_sub (g : ℕ → ℝ) (c : ℝ) (s : ℂ) :
    zmKernel (fun n => g n - c * n) s =
      fun t => zmKernel g s t - (c : ℂ) * zmKernel zmCount s t := by
  funext t
  simp only [zmKernel, zmCount, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

set_option maxHeartbeats 1600000 in
private lemma zm_mellin_sub (g : ℕ → ℝ) (c : ℝ)
    (hg : g =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)))
    {s : ℂ} (hs : 1 < s.re) :
    mellin (zmStep (fun n => g n - c * n)) (-s) =
      (∫ t in Set.Ioi (1 : ℝ), zmKernel g s t) -
        (c : ℂ) * ∫ t in Set.Ioi (1 : ℝ), zmKernel zmCount s t := by
  have hgint : IntegrableOn (zmKernel g s) (Set.Ioi 1) :=
    zmKernel_integrable g zero_le_one hg hs
  have hnint : IntegrableOn (zmKernel zmCount s) (Set.Ioi 1) :=
    zmKernel_integrable zmCount zero_le_one zmCount_isBigO hs
  rw [zmStep_mellin_eq, zmKernel_sub]
  rw [integral_sub hgint (hnint.const_mul (c : ℂ))]
  rw [integral_const_mul]

set_option maxHeartbeats 1600000 in
theorem zeta_mellin (f : ℕ → ℝ) (hpos : ∀ n, 0 ≤ f n)
    (c a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hmain : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop]
      (fun n => (n : ℝ) ^ (1 : ℝ)))
    (hO : (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, f k) - c * n) =O[atTop]
      (fun n => (n : ℝ) ^ a)) :
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {s : ℂ | a < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        F s + (c : ℂ) * riemannZeta s =
          LSeries (fun n => (f n : ℂ)) s := by
  let g : ℕ → ℝ := fun n => zmSum f n - c * n
  let B : ℝ → ℂ := zmStep g
  let F : ℂ → ℂ := fun s => s * mellin B (-s)
  have hg : g =O[atTop] (fun n : ℕ => (n : ℝ) ^ a) := hO
  have hmain' : zmSum f =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := hmain
  refine ⟨F, ?_, ?_⟩
  · intro s hs
    change a < s.re at hs
    have hM : DifferentiableAt ℂ (mellin B) (-s) :=
      zmStep_mellin_differentiableAt g ha hg hs
    have hneg : DifferentiableAt ℂ (fun z : ℂ => -z) s :=
      differentiableAt_id.neg
    have hcomp : DifferentiableAt ℂ (fun z : ℂ => mellin B (-z)) s :=
      hM.comp s hneg
    exact (differentiableAt_id.mul hcomp).differentiableWithinAt
  · intro s hs
    have hf := zm_LSeries_eq_integral f hpos hmain' hs
    have hz := zm_zeta_eq_integral hs
    have hsub := zm_mellin_sub (zmSum f) c hmain' hs
    change s * mellin (zmStep (fun n => zmSum f n - c * n)) (-s) +
      (c : ℂ) * riemannZeta s = LSeries (fun n => (f n : ℂ)) s
    rw [hsub, hz, hf]
    ring

end

end NumberField
