/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Bounds

@[expose] public noncomputable section
namespace NFQuarter
open Filter Topology HurwitzZeta Complex
open scoped Real

set_option maxHeartbeats 900000 in
lemma shift_sum (w : ℂ) (s : ℝ) (hs : 0 < s) (L : ℂ)
    (hl : HasSum (fun n : ℕ => w^n / (n:ℂ)^(s:ℂ)) L) :
    (1-w)*L = w - ∑' n, Δ w s n := by
  have h1 := (hasSum_nat_add_iff' 1).mpr hl
  have h2 := (hasSum_nat_add_iff' 2).mpr hl
  have hz : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  simp only [Finset.sum_range_succ,Nat.cast_zero,
    Nat.cast_one,Finset.sum_range_zero,zero_add,pow_one,zero_cpow hz,one_cpow,
    div_zero,div_one,sub_zero] at h1 h2
  have h : HasSum (Δ w s) (w*L-(L-w)) := by
    refine ((h1.mul_left w).sub h2).congr_fun ?_
    intro n
    simp only [Δ,ofReal_sub,ofReal_cpow (show 0 ≤ (n:ℝ)+1 by positivity),
      ofReal_cpow (show 0 ≤ (n:ℝ)+2 by positivity),ofReal_neg,cpow_neg,
      ofReal_add,ofReal_natCast,ofReal_one,ofReal_ofNat,Nat.cast_add,Nat.cast_one,
      Nat.cast_ofNat,div_eq_mul_inv,pow_succ]
    ring
  rw [h.tsum_eq]; ring

set_option maxHeartbeats 900000 in
lemma boundary_left (w : ℂ) (hw : ‖w‖ = 1) (a : ℝ) (ha : (a : UnitAddCircle) ≠ 0)
    (he : w = exp (2 * π * I * a)) :
    (1-w)*expZeta a 1 = w - ∑' n, Δ w 1 n := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (continuous_ofReal.tendsto (1:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
  have hu : Tendsto (fun t : ℝ => (w,t)) (𝓝[>] 1)
      (𝓝[{q : ℂ × ℝ | ‖q.1‖ ≤ 1 ∧ 1 ≤ q.2 ∧ q.2 ≤ 2}] (w,1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1:ℝ)<2))]
      with t h1 h2 using ⟨hw.le,le_of_lt h1,le_of_lt h2⟩
  have hc := (cont_sum (w,1) ⟨hw.le,le_rfl,by norm_num⟩).tendsto.comp hu
  have hL := ((differentiable_expZeta_of_ne_zero ha 1).continuousAt.tendsto.comp ht).const_mul (1-w)
  refine tendsto_nhds_unique hL ((hc.const_sub w).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  symm
  apply shift_sum w s (by exact lt_trans zero_lt_one hs)
  refine (hasSum_expZeta_of_one_lt_re a (s := (s:ℂ)) hs).congr_fun ?_
  intro n
  rw [he,mul_comm _ (n:ℂ),exp_nat_mul]
end NFQuarter
