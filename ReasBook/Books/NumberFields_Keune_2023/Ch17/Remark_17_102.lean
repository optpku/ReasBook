/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import NumberFields_Keune_2023.Ch17.Remark_17_102_ResidueNorm
public import Mathlib.GroupTheory.Index

@[expose] public section

noncomputable section

namespace ResidueNorm

universe u v

variable {k : Type u} [Field k] [Finite k] (l : ℕ) [CharP k l] [Fact l.Prime]

theorem ker_card_le (a b : k) (ha : a ≠ 0) :
    Nat.card (reduction k l a b).ker ≤ l := by
  classical
  let f := Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ l
  have hl := (Fact.out : Nat.Prime l).one_lt
  have hd : f.natDegree = l := by
    have h₁ := (Polynomial.natDegree_C_mul_le b Polynomial.X).trans Polynomial.natDegree_X_le
    have h₂ := Polynomial.natDegree_C_mul_X_pow l a ha
    exact (Polynomial.natDegree_add_eq_right_of_natDegree_lt
      (h₁.trans_lt (hl.trans_eq h₂.symm))).trans h₂
  have hn : f ≠ 0 := by
    intro he
    rw [he, Polynomial.natDegree_zero] at hd
    omega
  let S := f.roots.toFinset
  have hmem (x : (reduction k l a b).ker) : (x:k) ∈ S := by
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot]
    simpa [f] using (mem_ker_iff k l a b x).mp x.property
  have hle := Nat.card_le_card_of_injective (fun x : (reduction k l a b).ker => (⟨x.val,hmem x⟩ : S))
    (fun x y h => Subtype.ext (congrArg (fun z : S => z.val) h))
  rw [Nat.card_eq_fintype_card (α:=↥S),Fintype.card_coe] at hle
  exact hle.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans_eq hd))

theorem coker_card_eq_ker_card (a b : k) :
    Nat.card (k ⧸ (reduction k l a b).range) = Nat.card (reduction k l a b).ker := by
  let f := reduction k l a b
  change f.range.index = Nat.card f.ker
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=f.range))
  rw [AddSubgroup.card_mul_index,← AddSubgroup.index_ker,AddSubgroup.index_mul_card]

theorem coker_card_le (a b : k) (ha : a ≠ 0) :
    Nat.card (k ⧸ (reduction k l a b).range) ≤ l := by
  rw [coker_card_eq_ker_card]
  exact ker_card_le l a b ha

theorem subgroup_index_le_of_cokernel {G : Type v} [CommGroup G] (a b : k) (ha : a ≠ 0)
    (H K : Subgroup G) (e : G ⧸ (H ⊔ K) ≃ (k ⧸ (reduction k l a b).range)) :
    (H ⊔ K).index ≤ l := by
  exact (Nat.card_congr e).trans_le (coker_card_le l a b ha)

end ResidueNorm
