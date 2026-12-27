/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! # Lemma 16.46 · Keune, *Number Fields* -/

@[expose] public section

namespace RationalHilbertSymbol

/-- An odd integer is a unit modulo `8`. -/
lemma isUnit_intCast_zmod_eight (a : ℤ) (ha : Odd a) : IsUnit (a : ZMod 8) := by
  have h : ((a % 8 : ℤ) : ZMod 8) = (a : ZMod 8) := ZMod.intCast_mod a 8
  rw [← h]
  have hmem : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 ∨
      a % 8 = -7 ∨ a % 8 = -5 ∨ a % 8 = -3 ∨ a % 8 = -1 := by
    rcases ha with ⟨t, rfl⟩
    omega
  rcases hmem with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

structure OddUnitClass (a : ℤ) where
  /-- The residue class of `a` modulo `8`, as a unit of `ZMod 8`. -/
  unit : (ZMod 8)ˣ

  j : ℤ

  k : ℤ
  /-- The representative reduces to `a` modulo `8`. -/
  unit_spec : (unit : ZMod 8) = (a : ZMod 8)

  sign_mul_five_pow : (unit : ZMod 8) = (-1) ^ (j % 2).natAbs * 5 ^ (k % 2).natAbs

private theorem residue_data (a : ℤ) (ha : Odd a) :
    (a ≡ (-1) ^ (((a - 1) / 2) % 2).natAbs * 5 ^ (((a ^ 2 - 1) / 8) % 2).natAbs [ZMOD 8]) ∧
    (-1 : ℤ) ^ (((a - 1) / 2) % 2).natAbs = ZMod.χ₄ (a : ZMod 4) ∧
    (-1 : ℤ) ^ (((a ^ 2 - 1) / 8) % 2).natAbs = ZMod.χ₈ (a : ZMod 8) := by
  let r := a % 8
  have he : a = 8 * (a / 8) + r := by dsimp [r]; omega
  have hs : a ^ 2 = 16 * ((4 * (a / 8) + r) * (a / 8)) + r ^ 2 := by
    conv_lhs => rw [he]
    ring
  have hj : (a - 1) / 2 % 2 = (r - 1) / 2 % 2 := by omega
  have hk : (a ^ 2 - 1) / 8 % 2 = (r ^ 2 - 1) / 8 % 2 := by omega
  have h4 : (a : ZMod 4) = (r : ZMod 4) := by
    apply (ZMod.intCast_eq_intCast_iff ..).mpr
    change a % 4 = r % 4
    omega
  have h8 : (a : ZMod 8) = (r : ZMod 8) := (ZMod.intCast_mod a 8).symm
  rw [hj, hk, h4, h8]
  change (r = _ % 8) ∧ _ ∧ _
  have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    obtain ⟨t, ht⟩ := ha
    dsimp [r]
    omega
  rcases hr with hr | hr | hr | hr <;> rw [hr] <;> decide

/-- The residue class modulo `8` of an odd integer, constructed explicitly from the canonical
unit `ZMod.unitOfIsCoprime a ⋯`. -/
def oddUnitClass (a : ℤ) (ha : Odd a) : OddUnitClass a where
  unit := ZMod.unitOfIsCoprime a
    ((ZMod.coe_int_isUnit_iff_isCoprime a 8).mp (isUnit_intCast_zmod_eight a ha) |>.symm)
  j := (a - 1) / 2
  k := (a ^ 2 - 1) / 8
  unit_spec := ZMod.coe_unitOfIsCoprime a _
  sign_mul_five_pow := by
    rw [ZMod.coe_unitOfIsCoprime]
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat] using
      (ZMod.intCast_eq_intCast_iff _ _ 8).2 (residue_data a ha).1

/-- Companion to `oddUnitClass`: the unit part reduces to `a` modulo `8`. -/
lemma oddUnitClass_unit_cast {a : ℤ} {ha : Odd a} :
    ((oddUnitClass a ha).unit : ZMod 8) = (a : ZMod 8) :=
  (oddUnitClass a ha).unit_spec

lemma oddUnitClass_unit_eq_sign_mul_five_pow {a : ℤ} {ha : Odd a} :
    ((oddUnitClass a ha).unit : ZMod 8) =
      (-1) ^ (((a - 1) / 2) % 2).natAbs * 5 ^ (((a ^ 2 - 1) / 8) % 2).natAbs :=
  (oddUnitClass a ha).sign_mul_five_pow

theorem modEq_neg_one_pow_mul_five_pow (a : ℤ) (ha : Odd a) :
    ∃ j ∈ ({0, 1} : Finset ℕ), ∃ k ∈ ({0, 1} : Finset ℕ), a ≡ (-1) ^ j * 5 ^ k [ZMOD 8] := by
  refine ⟨_, ?_, _, ?_, (residue_data a ha).1⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega

theorem eq_neg_one_pow_mul_five_pow_unique {a : ℤ} (ha : Odd a)
    {j j' k k' : ℕ} (hj : j ∈ ({0, 1} : Finset ℕ)) (hk : k ∈ ({0, 1} : Finset ℕ))
    (hj' : j' ∈ ({0, 1} : Finset ℕ)) (hk' : k' ∈ ({0, 1} : Finset ℕ))
    (h : a ≡ (-1) ^ j * 5 ^ k [ZMOD 8]) (h' : a ≡ (-1) ^ j' * 5 ^ k' [ZMOD 8]) :
    j = j' ∧ k = k' := by
  have e := h.symm.trans h'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk hj' hk'
  rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl <;>
    rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | exfalso; exact (by decide : ¬ _) e

theorem modEq_neg_one_pow_div_two_mul_five_pow_div_eight (a : ℤ) (ha : Odd a) :
    a ≡ (-1) ^ (((a - 1) / 2) % 2).natAbs * 5 ^ (((a ^ 2 - 1) / 8) % 2).natAbs [ZMOD 8] := (residue_data a ha).1

theorem neg_one_pow_div_two_eq_chi_four (a : ℤ) (ha : Odd a) :
    (-1 : ℤ) ^ (((a - 1) / 2) % 2).natAbs = ZMod.χ₄ (a : ZMod 4) := (residue_data a ha).2.1

theorem neg_one_pow_div_eight_eq_chi_eight (a : ℤ) (ha : Odd a) :
    (-1 : ℤ) ^ (((a ^ 2 - 1) / 8) % 2).natAbs = ZMod.χ₈ (a : ZMod 8) := (residue_data a ha).2.2

end RationalHilbertSymbol
