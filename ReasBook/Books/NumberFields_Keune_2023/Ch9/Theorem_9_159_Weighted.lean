/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Shift

@[expose] public noncomputable section
namespace NFQuarter
open Finset
variable {a N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

lemma weighted (hn : N = 4 * a) (hp : χ.IsPrimitive) :
    (∑ k ∈ range N, χ k * (k:ℂ)) = -(2*(a:ℂ)) * ∑ k ∈ range (2*a), χ k := by
  let f (k : ℕ) := χ k * (k:ℂ)
  have hh : (∑ k ∈ range N, f k) = (∑ k ∈ range (2*a+2*a), f k) :=
    congrArg (fun t => ∑ k ∈ range t, f k) (by omega)
  rw [hh,sum_range_add,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold f
  rw [Nat.add_comm (2*a),Nat.cast_add,half_shift χ hn hp]
  push_cast
  ring

set_option maxHeartbeats 1100000 in
lemma reflect (hn : N = 4 * a) (hp : χ.IsPrimitive) (ho : χ (-1) = -1) (k : ℕ) (hk : k ≤ a) :
    χ ((2*a-k:ℕ):ZMod N) = χ k := by
  have e : ((2*a-k:ℕ):ZMod N) = -((k:ZMod N) + ((2*a:ℕ):ZMod N)) := by
    rw [Nat.cast_sub (by omega),eq_neg_iff_add_eq_zero]
    linear_combination half_mul hn
  rw [e,neg_eq_neg_one_mul,map_mul,ho,half_shift χ hn hp,neg_one_mul,neg_neg]

lemma quarter (hn : N = 4 * a) (hp : χ.IsPrimitive) (ho : χ (-1) = -1) :
    (∑ k ∈ range (2*a), χ k) = (∑ k ∈ range a, χ k) + ∑ k ∈ range a, χ (↑(k+1:ℕ)) := by
  have he := sum_range_add (fun k : ℕ => χ k) a a
  rw [← two_mul] at he
  rw [he,← sum_range_reflect (fun i => χ (↑(a+i:ℕ))) a]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show a+(a-1-k) = 2*a-(k+1) by omega,reflect χ hn hp ho _ (by omega)]

set_option maxHeartbeats 1100000 in
lemma reduced (hn : N = 4 * a) (hp : χ.IsPrimitive) (ho : χ (-1) = -1) (ha : 1 < a) :
    (∑ k ∈ range N, χ k * (k:ℂ)) = -(4*(a:ℂ)) * ∑ k ∈ Icc 1 a, χ k := by
  have h0 : χ 0 = 0 := by simpa using even_zero χ hn 0
  have ht : χ a = 0 := by
    apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime,hn]
    intro hc
    have h := hc.of_dvd_right (dvd_mul_left a 4)
    exact ha.ne' (by simpa [Nat.Coprime] using h)
  have ee := sum_range_succ' (fun k : ℕ => χ k) a
  rw [sum_range_succ,Nat.cast_zero,h0,ht,add_zero,add_zero] at ee
  have ei : (∑ k ∈ Icc 1 a, χ k) = ∑ k ∈ range a, χ (↑(k+1:ℕ)) := by
    have e := sum_range_add_sum_Ico (fun k : ℕ => χ k) (by omega : 1 ≤ a+1)
    rw [sum_range_one,Nat.cast_zero,h0,zero_add,show Ico 1 (a+1) = Icc 1 a by ext; simp,sum_range_succ',
      Nat.cast_zero,h0,add_zero] at e
    exact e
  rw [weighted χ hn hp,quarter χ hn hp ho,ee,ei];ring
end NFQuarter
