/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_48_Euler
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain Filter Topology
namespace NumberField.Modulus.NFDensity
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

set_option maxHeartbeats 1800000 in
/-- A continuous logarithm on the open ray has a finite limit when
the exponential tends to a nonzero number. On a short interval the
difference from the logarithm normalized at that number is constant. -/
lemma branch_limit {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Ioi 1)) {z : ℂ}
    (hz : z ≠ 0) (he : Tendsto (fun x => Complex.exp (f x)) (𝓝[>] 1) (𝓝 z)) :
    ∃ a, Tendsto f (𝓝[>] 1) (𝓝 a) := by
  let u (x : ℝ) := Complex.exp (f x) / z
  have hu : Tendsto u (𝓝[>] 1) (𝓝 1) := by
    simpa only [div_self hz] using he.div_const z
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hu (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane))
  let v (x : ℝ) := f x - Complex.log (u x)
  have hcont : ContinuousOn v (Set.Ioo 1 b) := by
    intro x hx
    have hc := hf.continuousAt (isOpen_Ioi.mem_nhds hx.1)
    have huc : ContinuousAt u x := (Complex.continuous_exp.continuousAt.comp hc).div_const z
    exact (hc.sub ((continuousAt_clog (hb' hx)).comp huc)).continuousWithinAt
  have hex (x : ℝ) : Complex.exp (v x) = z := by
    have h : u x ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) hz
    unfold v
    rw [Complex.exp_sub,Complex.exp_log h]
    exact div_div_cancel₀ (Complex.exp_ne_zero _)
  change 1 < b at hb
  obtain ⟨c,hc⟩ := exists_between hb
  have hg : Tendsto (fun x => v c + Complex.log (u x)) (𝓝[>] 1) (𝓝 (v c + Complex.log 1)) :=
    tendsto_const_nhds.add ((continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hu)
  refine ⟨_,hg.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hb] with x hx
  have hv := Complex.isCoveringMap_exp.constOn_of_comp isPreconnected_Ioo hcont
    (fun i _ j _ => Subtype.ext ((hex i).trans (hex j).symm)) (show c ∈ Set.Ioo 1 b from hc) hx
  rw [hv]
  exact sub_add_cancel _ _

set_option maxHeartbeats 1800000 in
lemma nontrivial_prime_limit {χ : DirichletChar K M} (hχ : χ ≠ 1) :
    Tendsto (fun s => primes M χ s / (D s : ℂ)) (𝓝[>] 1) (𝓝 0) := by
  obtain ⟨F,hF,hEq,hne⟩ := exists_analytic_dirichletSeries_nonzero_at_one hχ
  have ho : IsOpen {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h1 : (1:ℂ) ∈ {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} := by
    change 1 - (Module.finrank ℚ K : ℝ)⁻¹ < 1
    exact sub_lt_self 1 (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
  let f (s : ℝ) := Ideal.idealCharacterEulerLog (dirichletCharCoeff M χ) (s:ℂ)
  have hl : Tendsto (fun s => Complex.exp (f s)) (𝓝[>] 1) (𝓝 (F 1)) := by
    refine ((ho.analyticOn_iff_analyticOnNhd.mp hF 1 h1).continuousAt.tendsto.comp real_one).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hEq s hs).trans (exponential M χ hs).symm
  obtain ⟨a,ha⟩ := branch_limit (elog_continuous M χ) hne hl
  have hb := Ideal.idealCharacter_log_boundedDifference _ (ideal_char M χ) (at_one M χ)
  unfold Asymptotics.IsBoundedDifferenceNear at hb
  obtain ⟨C,hC⟩ := hb.bound
  have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[{z : ℂ | 1 < z.re}] (1:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨real_one,by filter_upwards [self_mem_nhdsWithin] with s hs using hs⟩
  have hd : Tendsto D (𝓝[>] 1) atTop := tendsto_neg_log_sub_one_nhdsGT_one_atTop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    ?_ ((ha.norm.add_const C).div_atTop hd)
  filter_upwards [ht.eventually hC,hd.eventually (eventually_gt_atTop (0:ℝ))] with s hc hs
  have h : ‖f s - primes M χ s‖ ≤ C := by
    simpa only [f,primes,Pi.sub_apply,norm_one,mul_one] using hc
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le]
  apply div_le_div_of_nonneg_right _ hs.le
  simpa only [sub_sub_cancel] using (norm_sub_le (f s) (f s - primes M χ s)).trans
    (add_le_add_right h _)

end NumberField.Modulus.NFDensity
