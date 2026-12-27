/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_161_Class

@[expose] public noncomputable section
namespace NFHalf
open Finset
variable {N a : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

set_option maxHeartbeats 1100000 in
lemma twice_perm (hn : N = 2 * a + 1) (f : ℕ → ℂ) :
    (∑ k ∈ range N, f (if k ≤ a then 2*k else 2*k-N)) = ∑ k ∈ range N, f k := by
  let d := fun k : ℕ => if k ≤ a then 2*k else 2*k-N
  have hi : Set.InjOn d (range N) := by
    intro i hi j hj hij
    simp only [mem_coe,mem_range] at hi hj
    unfold d at hij
    split_ifs at hij <;> omega
  have hh : (range N).image d = range N := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      rw [mem_range] at hi ⊢
      unfold d;split <;> omega
    · rw [card_image_of_injOn hi]
  exact (sum_image (f := f) hi).symm.trans (congrArg (fun s => ∑ k ∈ s, f k) hh)

set_option maxHeartbeats 1100000 in
lemma half_weight (hn : N = 2 * a + 1) (h0 : χ 0 = 0) (hne : χ ≠ 1) (h2 : χ 2 ^ 2 = 1) :
    (2-χ 2) * (∑ n ∈ range N, χ n * (n:ℂ)) = -(N:ℂ) * ∑ n ∈ Icc 1 a, χ n := by
  have ht : (∑ k ∈ range N, χ k) = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hne]
    symm
    refine sum_bij' (fun j _ => j.val) (fun k _ => (k:ZMod N)) (fun j _ => mem_range.mpr j.val_lt)
      (fun _ _ => mem_univ _) (fun j _ => ZMod.natCast_zmod_val j) ?_ ?_
    · intro k hk; rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hk)]
    · intro j _;rw [ZMod.natCast_zmod_val]
  have hi : (∑ k ∈ range N, if k ≤ a then χ k else 0) = ∑ k ∈ Icc 1 a, χ k := by
    rw [← sum_filter,show (range N).filter (· ≤ a) = range (a+1) by ext; simp; omega]
    have e := sum_range_add_sum_Ico (fun k : ℕ => χ k) (by omega : 1 ≤ a+1)
    rw [sum_range_one,Nat.cast_zero,h0,zero_add,show Ico 1 (a+1) = Icc 1 a by ext; simp] at e
    exact e.symm
  let f := fun k : ℕ => χ k * (k:ℂ)
  have he : χ 2 * (∑ k ∈ range N, f k) =
      2 * (∑ k ∈ range N, f k) - N * (∑ k ∈ range N, χ k) + N * ∑ k ∈ Icc 1 a, χ k := by
    conv_lhs => rw [← twice_perm hn f]
    rw [← hi,mul_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    unfold f
    split
    · rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,map_mul]
      linear_combination χ k * 2 * k * h2
    · rename_i hk'
      rw [Nat.cast_sub (by omega : N ≤ 2*k),Nat.cast_sub (by omega : N ≤ 2*k),
        ZMod.natCast_self,sub_zero,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,map_mul]
      linear_combination χ k * (2*k - (N:ℂ)) * h2
  rw [ht,mul_zero,sub_zero] at he
  unfold f at he
  linear_combination -he
end NFHalf
