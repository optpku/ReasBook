/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_141_Identification

@[expose] public noncomputable section
namespace NFSign
open Polynomial Finset Complex
variable {p : ℕ} [hp : Fact p.Prime]

set_option maxHeartbeats 1200000 in
lemma sine_factor (j : ℕ) (hj : j < p) :
    zetaC p ^ j - zetaC p ^ (p-j) =
      I * ((2 * Real.sin (2 * Real.pi * j / p) : ℝ) : ℂ) := by
  let θ : ℝ := 2 * Real.pi * j / p
  have he : zetaC p ^ j = exp ((θ : ℂ) * I) := by
    rw [zetaC,← exp_nat_mul]
    unfold θ
    push_cast
    congr 1
    ring
  have ei : zetaC p ^ (p-j) = exp (-((θ : ℂ) * I)) := by
    rw [exp_neg,← he]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,Nat.sub_add_cancel hj.le]
    exact (Complex.isPrimitiveRoot_exp p hp.out.ne_zero).pow_eq_one
  rw [he,ei,← neg_mul,exp_mul_I,exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  change _ = I * ((2 * Real.sin θ : ℝ) : ℂ)
  rw [ofReal_mul,ofReal_ofNat,ofReal_sin]
  ring

set_option maxHeartbeats 1200000 in
lemma sine_pos (j : ℕ) (hj : 0 < j) (hk : 2 * j < p) :
    0 < Real.sin (2 * Real.pi * j / p) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  apply (div_lt_iff₀ hp0).mpr
  have ht : (2:ℝ)*j < p := by exact_mod_cast hk
  nlinarith [mul_lt_mul_of_pos_left ht Real.pi_pos]

lemma sine_neg (j : ℕ) (hj : j < p) (hk : p < 2 * j) :
    0 < -Real.sin (2 * Real.pi * j / p) := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [← Real.sin_two_pi_sub]
  have e : 2 * Real.pi - 2 * Real.pi * j / p = 2 * Real.pi * ((p-j:ℕ):ℝ) / p := by
    rw [Nat.cast_sub hj.le]
    field_simp
  rw [e]
  exact sine_pos _ (by omega) (by omega)

set_option maxHeartbeats 1200000 in
lemma R_phase (m : ℕ) (h : p = 2 * m + 1) :
    ∃ r : ℝ, 0 < r ∧ aeval (zetaC p) (R p m) = (r:ℂ) * (if p%4 = 1 then 1 else I) := by
  let t := m - m/2
  let f := fun i : ℕ => 2 * Real.sin (2 * Real.pi * ((2*i+1 : ℕ):ℝ) / p)
  let x := ∏ i ∈ range t, f i
  let y := ∏ i ∈ range (m/2), - f (t+i)
  have hx : 0 < x := by
    refine prod_pos fun i hi => mul_pos (by norm_num) (sine_pos _ (by omega) ?_)
    rw [mem_range] at hi
    unfold t at *
    omega
  have hy : 0 < y := by
    refine prod_pos fun i hi => ?_
    rw [mem_range] at hi
    unfold f
    rw [← mul_neg]
    apply mul_pos (by norm_num)
    apply sine_neg <;> unfold t at * <;> omega
  refine ⟨x*y,mul_pos hx hy,?_⟩
  have e : aeval (zetaC p) (R p m) = ∏ i ∈ range m, (I * (f i : ℂ)) := by
    rw [R,map_prod]
    refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [map_sub,map_pow,map_pow,aeval_X]
    exact sine_factor _ (by omega)
  have ep : (∏ i ∈ range (m/2), I * (f (t+i) : ℂ)) =
      (-I)^(m/2) * (y : ℂ) := by
    unfold y
    rw [ofReal_prod,← card_range (m/2),← prod_const,card_range,← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => by simp)
  rw [e,show m = t + m/2 from by unfold t;omega,prod_range_add,ep,
    prod_mul_distrib,prod_const,card_range,← ofReal_prod,ofReal_mul]
  change I^t * (x : ℂ) * ((-I)^(m/2) * (y : ℂ)) = _
  have eq : I^t * (-I)^(m/2) = if p%4 = 1 then 1 else I := by
    have e1 : I^(m/2) * (-I)^(m/2) = 1 := by
      rw [← mul_pow,mul_neg,I_mul_I,neg_neg,one_pow]
    split
    · rwa [show t = m/2 by unfold t;omega]
    · rw [show t = m/2+1 by unfold t;omega,pow_succ',mul_assoc,e1,mul_one]
  rw [← eq]
  ring
end NFSign
