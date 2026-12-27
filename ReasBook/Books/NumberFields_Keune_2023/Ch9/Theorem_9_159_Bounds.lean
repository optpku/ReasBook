/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.LSeries.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public noncomputable section
namespace NFQuarter
open Filter Topology

def Δ (w : ℂ) (s : ℝ) (n : ℕ) : ℂ :=
  w ^ (n + 2) * ((((n : ℝ) + 1) ^ (-s) - ((n : ℝ) + 2) ^ (-s) : ℝ) : ℂ)

set_option maxHeartbeats 900000 in
lemma diff_bound {x y s : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (ha : 1 ≤ s) (hb : s ≤ 2) :
    x^(-s) - y^(-s) ≤ 2*(1/x-1/y) := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hr : x/y ≤ 1 := (div_le_one hy').mpr hy
  have hl := Real.rpow_le_rpow_of_exponent_ge (div_pos hx' hy') hr hb
  rw [Real.rpow_two] at hl
  have hu := Real.rpow_le_rpow_of_exponent_le hx (show -s ≤ -1 by linarith)
  rw [Real.rpow_neg_one] at hu
  calc
    _ = x^(-s) * (1 - (x/y)^s) := by
      rw [Real.div_rpow hx'.le hy'.le,mul_sub,mul_one,← mul_div_assoc,
        ← Real.rpow_add hx',neg_add_cancel,Real.rpow_zero,one_div,Real.rpow_neg hy'.le]
    _ ≤ x⁻¹ * (1-(x/y)^2) := by
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hl 1) (by positivity : 0 ≤ x^(-s)) |>.trans <| mul_le_mul_of_nonneg_right hu
        (by nlinarith [div_pos hx' hy'] : 0 ≤ 1-(x/y)^2)
    _ ≤ _ := by field_simp; nlinarith [sq_nonneg (x-y)]

set_option maxHeartbeats 900000 in
lemma bound_sum : Summable (fun n : ℕ => 2*(1/((n:ℝ)+1) - 1/((n:ℝ)+2))) := by
  apply summable_of_sum_range_le (c := 2)
  · intro n
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith)))
  intro n
  have h := Finset.sum_range_sub' (fun k : ℕ => 1/((k:ℝ)+1)) n
  simp only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two,Nat.cast_zero,zero_add] at h
  rw [← Finset.mul_sum,h]
  linarith [show 0 < 1/((n:ℝ)+1) by positivity]

set_option maxHeartbeats 900000 in
lemma cont_sum : ContinuousOn (fun q : ℂ × ℝ => ∑' n, Δ q.1 q.2 n)
    {q : ℂ × ℝ | ‖q.1‖ ≤ 1 ∧ 1 ≤ q.2 ∧ q.2 ≤ 2} := by
  refine continuousOn_tsum (f := fun n (q : ℂ × ℝ) => Δ q.1 q.2 n) ?_ bound_sum ?_
  · intro n
    unfold Δ
    apply Continuous.continuousOn
    fun_prop (disch := positivity)
  rintro n ⟨w,s⟩ ⟨hw,ha,hb⟩
  change ‖w‖ ≤ 1 at hw
  change 1 ≤ s at ha
  have hn : 0 ≤ ((n:ℝ)+1)^(-s) - ((n:ℝ)+2)^(-s) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
  change ‖Δ w s n‖ ≤ _
  rw [Δ,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  exact (mul_le_of_le_one_left hn (pow_le_one₀ (norm_nonneg w) hw)).trans
    (diff_bound (by simp) (by linarith) ha hb)
end NFQuarter
