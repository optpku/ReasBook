/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.LinearAlgebra.FreeModule.ModN
public import Mathlib.SetTheory.Cardinal.NatCard
public import NumberFields_Keune_2023.Ch4.Definition_4_128_Invariants
public import NumberFields_Keune_2023.Ch4.Theorem_4_132_TwoRank

@[expose] public section

noncomputable section

universe u

namespace CommGroup

def GroupInvariants.count {A : Type u} [CommGroup A] [Finite A] (c : GroupInvariants A) : ℕ :=
  (Finset.univ.filter (fun i : Fin c.k ↦ 2 ∣ c.d i)).card

theorem count_def {A : Type u} [CommGroup A] [Finite A] (c : GroupInvariants A) :
    c.count = (Finset.univ.filter (fun i : Fin c.k ↦ 2 ∣ c.d i)).card := rfl

def IsEvenInvariantCount (A : Type u) [CommGroup A] [Finite A] (r : ℕ) : Prop :=
  ∃ c : GroupInvariants A, IsGroupInvariants A c ∧ c.count = r

theorem IsEvenInvariantCount.count {A : Type u} [CommGroup A] [Finite A] {r : ℕ}
    (h : IsEvenInvariantCount A r) :
    ∃ c : GroupInvariants A, IsGroupInvariants A c ∧ c.count = r := h

def twoTorsionSubgroup (A : Type u) [CommGroup A] : Subgroup A :=
  (powMonoidHom (α := A) 2).ker

theorem mem_twoTorsionSubgroup {A : Type u} [CommGroup A] (a : A) :
    a ∈ twoTorsionSubgroup A ↔ a * a = 1 := by simp [twoTorsionSubgroup, pow_two]

theorem squareSubgroup_mem_iff_isSquare {A : Type u} [CommGroup A] (a : A) :
    a ∈ Subgroup.square A ↔ IsSquare a := Subgroup.mem_square

theorem twoRank_eq_card_twoTorsionSubgroup (A : Type u) [CommGroup A] [Finite A] :
    Nat.card (twoTorsionSubgroup A) = 2 ^ twoRank A := by
  let f : Additive A →+ Additive A := zsmulAddGroupHom (2 : ℤ)
  haveI : Finite (Additive A) := ‹Finite A›
  have hf (a : A) : f (Additive.ofMul a) = 0 ↔ a ∈ twoTorsionSubgroup A := by
    change (2 : ℤ) • Additive.ofMul a = 0 ↔ a ^ 2 = 1
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul, ← ofMul_pow]
    rfl
  have hker : Nat.card (twoTorsionSubgroup A) = Nat.card f.ker :=
    Nat.card_congr {
      toFun := fun a ↦ ⟨Additive.ofMul a.1, (hf a.1).mpr a.2⟩
      invFun := fun a ↦ ⟨Additive.toMul a.1, (hf a.1.toMul).mp a.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [hker, pow_twoRank_eq_natCard]
  change Nat.card f.ker = Nat.card (Additive A ⧸ f.range)
  have h₁ := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  have h₂ := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, Nat.mul_comm] at h₁
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h₁.symm.trans h₂)

theorem twoRank_eq_card_modN (A : Type u) [CommGroup A] [Finite A] :
    Nat.card (ModN (Additive A) 2) = 2 ^ twoRank A := (pow_twoRank_eq_natCard A).symm

theorem eq_twoRank_of_two_pow_eq_card {A : Type u} [CommGroup A] [Finite A] {r : ℕ}
    (h : 2 ^ r = Nat.card (ModN (Additive A) 2)) :
    r = twoRank A := by
  exact Nat.pow_right_injective (by decide : 1 < 2) (h.trans (pow_twoRank_eq_natCard A).symm)

end CommGroup
