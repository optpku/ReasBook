/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

noncomputable section

universe u

namespace NumberField

open Classical in

def subgroupsOfOrder (G : Type u) [Group G] [Fintype G] (p : ℕ) : Finset (Subgroup G) :=
  Finset.univ.filter (fun H : Subgroup G ↦ Nat.card H = p)

section
variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open scoped Classical in
/-- Membership in `Υ`: a subgroup of a finite group `G` lies in `subgroupsOfOrder G p` exactly
when it has order `p`. -/
theorem mem_subgroupsOfOrder (p : ℕ) (H : Subgroup G) :
    H ∈ subgroupsOfOrder G p ↔ Nat.card H = p := by simp [subgroupsOfOrder]

lemma card_zpowers_of_exponent_prime (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1) {g : G} (hg : g ≠ 1) :
    Nat.card (Subgroup.zpowers g) = p := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_zpowers,orderOf_eq_prime (hexp g) hg]

lemma zpowers_eq_of_mem_order (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1)
    {H : Subgroup G} (hH : H ∈ subgroupsOfOrder G p) {g : G} (hg : g ≠ 1) :
    Subgroup.zpowers g = H ↔ g ∈ H := by
  refine ⟨fun h => h ▸ Subgroup.mem_zpowers g,fun h => ?_⟩
  exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h)
    (((mem_subgroupsOfOrder p H).mp hH).trans (card_zpowers_of_exponent_prime hp hexp hg).symm).le

theorem existsUnique_mem_subgroupsOfOrder_of_ne_one (hp : p.Prime) (hcard : Nat.card G = p ^ 2)
    (hexp : ∀ g : G, g ^ p = 1) {g : G} (hg : g ≠ 1) :
    ∃! H : Subgroup G, H ∈ subgroupsOfOrder G p ∧ g ∈ H := by
  refine ⟨Subgroup.zpowers g,⟨(mem_subgroupsOfOrder _ _).mpr (card_zpowers_of_exponent_prime hp hexp hg),Subgroup.mem_zpowers _⟩,?_⟩
  exact fun H h => ((zpowers_eq_of_mem_order hp hexp h.1 hg).mpr h.2).symm

open scoped Classical in
lemma filter_zpowers_eq_erase_one (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1)
    {H : Subgroup G} (hH : H ∈ subgroupsOfOrder G p) :
    ((Finset.univ.erase (1 : G)).filter fun g => Subgroup.zpowers g = H) =
      (Finset.univ.filter fun g => g ∈ H).erase 1 := by
  ext g
  by_cases h : g = 1
  · simp [h]
  simp [h,zpowers_eq_of_mem_order hp hexp hH h]

open scoped Classical in
theorem card_subgroupsOfOrder (hp : p.Prime) (hcard : Nat.card G = p ^ 2) (hexp : ∀ g : G, g ^ p = 1) :
    (subgroupsOfOrder G p).card = p + 1 := by
  have h : ∀ g ∈ Finset.univ.erase (1:G), Subgroup.zpowers g ∈ subgroupsOfOrder G p :=
    fun g hg => (mem_subgroupsOfOrder _ _).mpr (card_zpowers_of_exponent_prime hp hexp (Finset.mem_erase.mp hg).1)
  have hl (H : Subgroup G) (hH : H ∈ subgroupsOfOrder G p) :
      (∑ _g ∈ (Finset.univ.erase (1:G)).filter (fun g => Subgroup.zpowers g = H), (1:ℕ)) = p-1 := by
    rw [filter_zpowers_eq_erase_one hp hexp hH,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_erase_of_mem
      (by simp),← Finset.card_subtype, Finset.subtype_univ, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    exact congrArg (· - 1) ((mem_subgroupsOfOrder p H).mp hH)
  have hh := Finset.sum_fiberwise_of_maps_to h (fun _ => (1:ℕ))
  rw [Finset.sum_congr rfl hl,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    ← Nat.card_eq_fintype_card,hcard] at hh
  simp only [Nat.cast_id] at hh
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt)
  rw [hh]
  have he : p = (p-1)+1 := (Nat.sub_add_cancel hp.one_lt.le).symm
  generalize p - 1 = n at he ⊢
  rw [he]
  rw [show (n+1)^2 = (n+1+1)*n+1 by ring,Nat.add_sub_cancel]

end

end NumberField
