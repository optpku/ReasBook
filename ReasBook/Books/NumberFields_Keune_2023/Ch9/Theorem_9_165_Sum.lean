/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_165_Twist

@[expose] public noncomputable section
namespace NFTwist
open DirichletCharacter Finset
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

set_option maxHeartbeats 1200000 in
lemma sum_zero (hne : χ ≠ 1) (h0 : χ 0 = 0) :
    ∑ k ∈ Icc 1 (N-1), χ k = 0 := by
  have hn := NeZero.pos N
  have ht : (∑ k ∈ range N, χ k) = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hne]
    symm
    refine sum_bij' (fun j _ => j.val) (fun k _ => (k:ZMod N)) (fun j _ => mem_range.mpr j.val_lt)
      (fun _ _ => mem_univ _) (fun j _ => ZMod.natCast_zmod_val j) ?_ ?_
    · intro k hk;rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hk)]
    · intro j _;rw [ZMod.natCast_zmod_val]
  have e := sum_range_add_sum_Ico (fun k : ℕ => χ k) (by omega : 1 ≤ N)
  rw [sum_range_one,Nat.cast_zero,h0,zero_add,ht,show Ico 1 N = Icc 1 (N-1) by ext;simp;omega] at e
  exact e

lemma mirror (N : ℕ) (f : ℕ → ℂ) :
    ∑ k ∈ Icc 1 (N-1), f (N-k) = ∑ k ∈ Icc 1 (N-1), f k := by
  refine sum_bij' (fun k _ => N-k) (fun k _ => N-k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals intro k hk; simp only [mem_Icc] at *;omega

set_option maxHeartbeats 1200000 in
lemma paired (h : N % 4 = 1) (ho : χ (-1) = 1) (k : ℕ) (hk : k ∈ Icc 1 (N - 1)) :
    chiNegOne k * χ k + chiNegOne (↑(N-k:ℕ)) * χ (↑(N-k:ℕ)) + χ k =
      2*((if k%4 = 0 then χ k else 0) + (if (N-k)%4 = 0 then χ (↑(N-k:ℕ)) else 0)) := by
  have hn := NeZero.pos N
  rw [mem_Icc] at hk
  have he : χ (↑(N-k:ℕ)) = χ k := by
    rw [Nat.cast_sub (by omega : k ≤ N),ZMod.natCast_self,zero_sub,← neg_one_mul,map_mul,ho,one_mul]
  have ev (j : ℕ) : chiNegOne j = (ZMod.χ₄ j:ℂ) := rfl
  rw [he,ev,ev,ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> try omega
  all_goals push_cast; ring

set_option maxHeartbeats 1200000 in
lemma reduce (h : N % 4 = 1) (hp : χ.IsPrimitive) (hq : χ.IsQuadratic)
    (ho : χ (-1) = 1) (hn : 1 < N) :
    ∑ k ∈ Icc 1 N, chiNegOne k * χ k = 2*∑ j ∈ Icc 1 ((N-1)/4), χ j := by
  haveI : Fact (1 < N) := ⟨hn⟩
  have h0 : χ 0 = 0 := MulChar.map_nonunit χ not_isUnit_zero
  have hne : χ ≠ 1 := fun e => hn.ne ((eq_one_iff_conductor_eq_one.mp e).symm.trans hp)
  let f := fun k : ℕ => chiNegOne k * χ k
  let g := fun k : ℕ => if k%4 = 0 then χ k else 0
  have hi := sum_congr rfl (paired χ h ho)
  simp only [sum_add_distrib,← mul_sum] at hi
  rw [mirror N (fun k => chiNegOne k * χ k),mirror N (fun k => if k%4 = 0 then χ k else 0),sum_zero χ hne h0] at hi
  have hh : χ 4 = 1 := by
    have hu : IsUnit (2:ZMod N) := by
      have hc : Nat.Coprime 2 N := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      simpa using (ZMod.isUnit_iff_coprime 2 N).mpr hc
    obtain ⟨u,hu⟩ := hu
    rw [show (4:ZMod N) = 2^2 by norm_num,← hu,map_pow,← MulChar.pow_apply_coe,
      hq.sq_eq_one,MulChar.one_apply_coe]
  have hg : ∑ k ∈ Icc 1 (N-1), g k = ∑ j ∈ Icc 1 ((N-1)/4), χ j := by
    unfold g
    rw [← sum_filter]
    symm
    refine sum_bij' (fun j _ => 4*j) (fun k _ => k/4) ?_ ?_ ?_ ?_ ?_
    · intro j hj;simp only [mem_filter,mem_Icc] at *;omega
    · intro j hj;simp only [mem_filter,mem_Icc] at *;omega
    · intro j hj;omega
    · intro j hj;simp only [mem_filter,mem_Icc] at hj;omega
    · intro j hj;rw [Nat.cast_mul,Nat.cast_ofNat,map_mul,hh,one_mul]
  rw [show Icc 1 N = insert N (Icc 1 (N-1)) by ext;simp;omega,
    sum_insert (by simp;omega),ZMod.natCast_self,h0,mul_zero,zero_add,← hg]
  unfold g
  linear_combination hi/2
end NFTwist
