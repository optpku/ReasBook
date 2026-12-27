/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Corollary_8_90
public import NumberFields_Keune_2023.Ch8.Corollary_8_98_DirichletDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

universe u

open Filter

open scoped Topology NumberField

namespace NumberField

theorem tendsto_neg_log_sub_one_nhdsGT_one_atTop :
    Tendsto (fun s : ℝ ↦ -Real.log (s - 1)) (𝓝[>] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [sub_self, id_eq] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (1:ℝ))
          (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 1) (𝓝 1))).sub_const (1 : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (show 1 < s from hs)
  exact tendsto_neg_atBot_atTop.comp
    (Real.tendsto_log_nhdsGT_zero.comp hsub)

theorem tendsto_primeDirichletSeries_maximal_div_neg_log (K : Type u) [Field K] [NumberField K] :
    Tendsto
      (fun s : ℝ ↦
        primeDirichletSeries K {p : Ideal (𝓞 K) | p.IsMaximal} s / -Real.log (s - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
  obtain ⟨C, hC⟩ := elog_bound K
  let D : ℝ → ℝ := fun s : ℝ => -Real.log (s - 1)
  let P : ℝ → ℝ := fun s : ℝ =>
    primeDirichletSeries K {p : Ideal (𝓞 K) | p.IsMaximal} s
  let N : ℝ → ℝ := fun s : ℝ =>
    ‖((s - 1 : ℝ) : ℂ) * dedekindZeta K (s : ℂ)‖
  have hr : 0 < dedekindZeta_residue K :=
    dedekindZeta_residue_pos K
  have hD : Tendsto D (𝓝[>] 1) atTop :=
    tendsto_neg_log_sub_one_nhdsGT_one_atTop
  have hN : Tendsto N (𝓝[>] 1) (𝓝 (dedekindZeta_residue K)) := by
    simpa only [N, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  have hlog : Tendsto (fun s : ℝ => Real.log (N s)) (𝓝[>] 1)
      (𝓝 (Real.log (dedekindZeta_residue K))) :=
    hN.log hr.ne'
  have hNpos : ∀ᶠ s : ℝ in 𝓝[>] 1, 0 < N s :=
    hN.eventually (lt_mem_nhds hr)
  have hDpos : ∀ᶠ s : ℝ in 𝓝[>] 1, 0 < D s :=
    hD.eventually (eventually_gt_atTop (0 : ℝ))
  have hlog_eq : ∀ᶠ s : ℝ in 𝓝[>] 1,
      Real.log (N s) =
        Real.log ‖dedekindZeta K (s : ℂ)‖ - D s := by
    filter_upwards [self_mem_nhdsWithin, hNpos] with s hs hn
    have hs' : 0 < s - 1 := sub_pos.mpr hs
    have hn_eq : N s = (s - 1) * ‖dedekindZeta K (s : ℂ)‖ := by
      simp only [N, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs']
    have hz : ‖dedekindZeta K (s : ℂ)‖ ≠ 0 := by
      intro hz
      rw [hn_eq, hz, mul_zero] at hn
      exact (lt_irrefl (0 : ℝ)) hn
    rw [hn_eq, Real.log_mul hs'.ne' hz]
    dsimp only [D]
    ring
  have hlower : Tendsto
      (fun s : ℝ => (Real.log (N s) - C) / D s)
      (𝓝[>] 1) (𝓝 0) :=
    (hlog.sub_const C).div_atTop hD
  have hupper : Tendsto
      (fun s : ℝ => (Real.log (N s) + C) / D s)
      (𝓝[>] 1) (𝓝 0) :=
    (hlog.add_const C).div_atTop hD
  have hbounds : ∀ᶠ s : ℝ in 𝓝[>] 1,
      (Real.log (N s) - C) / D s ≤ P s / D s - 1 ∧
      P s / D s - 1 ≤ (Real.log (N s) + C) / D s := by
    filter_upwards [hC, hlog_eq, hDpos] with s hc he hd
    change |Real.log ‖dedekindZeta K (s : ℂ)‖ - P s| ≤ C at hc
    obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
    have hdiv : P s / D s - 1 = (P s - D s) / D s := by
      rw [sub_div, div_self hd.ne']
    rw [hdiv]
    constructor
    · apply div_le_div_of_nonneg_right _ hd.le
      linarith only [he, hc₂]
    · apply div_le_div_of_nonneg_right _ hd.le
      linarith only [he, hc₁]
  have herr : Tendsto (fun s : ℝ => P s / D s - 1)
      (𝓝[>] 1) (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      hlower hupper
      (hbounds.mono fun _ h => h.1)
      (hbounds.mono fun _ h => h.2)
  change Tendsto (fun s : ℝ => P s / D s) (𝓝[>] 1) (𝓝 1)
  simpa only [sub_add_cancel, zero_add] using herr.add_const (1 : ℝ)

end NumberField

end
