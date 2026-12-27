/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_141_Polynomials
public import Mathlib.RingTheory.RootsOfUnity.Lemmas

@[expose] public noncomputable section
namespace NFSign
open Polynomial Finset

set_option maxHeartbeats 1000000 in
lemma pair_prod (m : ℕ) (f : ℕ → ℂ) :
    (∏ i ∈ range m, f (2*i+1)*f (2*m+1-(2*i+1))) =
    ∏ i ∈ range (2*m), f (i+1) := by
  rw [prod_mul_distrib]
  have e : (∏ i ∈ range m, f (2*m+1-(2*i+1))) = ∏ i ∈ range m, f (2*i+2) := by
    rw [← prod_range_reflect (fun i => f (2*i+2)) m]
    exact prod_congr rfl (fun i hi => congrArg f (by rw [mem_range] at hi; omega))
  rw [e]
  clear e
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ,prod_range_succ,show 2*(m+1) = 2*m+1+1 by omega,
      prod_range_succ _ (2*m+1), prod_range_succ _ (2*m),← ih]
    ring

variable {p : ℕ} [hp : Fact p.Prime]
set_option maxHeartbeats 1000000 in
lemma R_square {z : ℂ} (hz : IsPrimitiveRoot z p) (m : ℕ) (h : p = 2 * m + 1) :
    aeval z (R p m) ^ 2 = (-1:ℂ)^m * p := by
  have ho : Odd p := ⟨m,h⟩
  have h2 := hz.pow_of_coprime 2 (Nat.coprime_two_left.mpr ho)
  have ht : IsPrimitiveRoot (z^2) (2*m+1) := h ▸ h2
  let f := fun j : ℕ => 1 - (z^2)^j
  unfold R
  rw [map_prod, ← prod_pow]
  have step (i : ℕ) (hi : i ∈ range m) :
      aeval z (X^(2*i+1)-X^(p-(2*i+1)) : ℤ[X]) ^ 2 =
        -1 * (f (2*i+1)*f (2*m+1-(2*i+1))) := by
    have hj : 2*i+1 < p := by rw [mem_range] at hi; omega
    have e : z^(2*i+1) * z^(p-(2*i+1)) = 1 := by
      rw [← pow_add,Nat.add_sub_of_le hj.le,hz.pow_eq_one]
    rw [map_sub,map_pow,map_pow,aeval_X]
    unfold f
    rw [← h,pow_right_comm z 2 (2*i+1),pow_right_comm z 2 (p-(2*i+1))]
    linear_combination (z^(2*i+1) * z^(p-(2*i+1)) - 1) * e
  rw [prod_congr rfl step,prod_mul_distrib,prod_const,card_range,pair_prod]
  unfold f
  rw [ht.prod_one_sub_pow_eq_order]
  simp [h]
end NFSign
