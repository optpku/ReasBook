/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Boundary

@[expose] public noncomputable section
namespace NFQuarter
open Filter Topology HurwitzZeta Complex
open scoped Real

set_option maxHeartbeats 1100000 in
lemma boundary_radial (w : ℂ) (hw : ‖w‖ = 1) (hp : 1 - w ∈ slitPlane) :
    (1-w)*(-log (1-w)) = w - ∑' n, Δ w 1 n := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)*w) (𝓝[<] 1) (𝓝 w) := by
    simpa using ((continuous_ofReal.tendsto (1:ℝ)).mul_const w).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
  have hu : Tendsto (fun t : ℝ => ((t:ℂ)*w,(1:ℝ))) (𝓝[<] 1)
      (𝓝[{q : ℂ × ℝ | ‖q.1‖ ≤ 1 ∧ 1 ≤ q.2 ∧ q.2 ≤ 2}] (w,1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht.prodMk_nhds tendsto_const_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))]
      with t h1 h2
    refine ⟨?_,le_rfl,by norm_num⟩
    simpa [norm_mul,hw,abs_of_pos (show 0 < t from h2)] using (show t < 1 from h1).le
  have hc := (cont_sum (w,1) ⟨hw.le,le_rfl,by norm_num⟩).tendsto.comp hu
  have hL := (ht.const_sub 1).mul ((continuousAt_clog hp).tendsto.comp (ht.const_sub 1)).neg
  refine tendsto_nhds_unique hL ((ht.sub hc).congr' ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with t h1 h2
  have h : ‖(t:ℂ)*w‖ < 1 := by
    simpa [norm_mul,hw,abs_of_pos (show 0 < t from h2)] using (show t < 1 from h1)
  symm
  apply shift_sum _ 1 zero_lt_one
  simpa using hasSum_taylorSeries_neg_log h

set_option maxHeartbeats 1100000 in
lemma exp_val (a : ℝ) (ha : (a : UnitAddCircle) ≠ 0) (h0 : 0 < a) (h1 : a < 1) :
    expZeta a 1 = -(Real.log (2 * Real.sin (π*a)) : ℂ) - (π*a-π/2)*I := by
  let t := Real.pi*a
  have ht : 0 < t := mul_pos Real.pi_pos h0
  have ht' : t < π := mul_lt_of_lt_one_right Real.pi_pos h1
  let w := exp (2*π*I*a)
  have hw : ‖w‖ = 1 := by simp [w,norm_exp]
  have hh : w = exp (↑(2*t:ℝ)*I) := by
    unfold w t;congr 1;push_cast;ring
  have hp : 1-w ∈ slitPlane := by
    left
    rw [hh,sub_re,one_re,exp_ofReal_mul_I_re,Real.cos_two_mul_eq_one_sub]
    nlinarith [Real.sin_pos_of_pos_of_lt_pi ht ht']
  have he : 1-w = ↑(2*Real.sin t:ℝ) * exp ((↑t-↑Real.pi/2)*I) := by
    rw [hh,exp_ofReal_mul_I,sub_mul,exp_sub,exp_pi_div_two_mul_I,div_eq_mul_inv,inv_I,
      exp_ofReal_mul_I,Real.cos_two_mul_eq_one_sub,Real.sin_two_mul]
    push_cast
    ring_nf
    simp [I_sq]
  have hz := (boundary_left w hw a ha rfl).trans (boundary_radial w hw hp).symm
  have eq := mul_left_cancel₀ (slitPlane_ne_zero hp) hz
  rw [eq,he,log_ofReal_mul (by have := Real.sin_pos_of_pos_of_lt_pi ht ht';positivity)
    (exp_ne_zero _),log_exp]
  · unfold t;push_cast; ring
  · simp;linarith [Real.pi_pos]
  · simp;linarith [Real.pi_pos]
end NFQuarter
