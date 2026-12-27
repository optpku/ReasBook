/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

@[expose] public section

universe u

open scoped NumberField

namespace IsPrimitiveRoot

theorem isUnit_one_sub_toInteger {K : Type u} [Field K] [CharZero K] {n : ℕ} [NeZero n]
    [IsCyclotomicExtension {n} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n)
    (h : ¬ IsPrimePow n) : IsUnit (1 - hζ.toInteger) := by
  letI : NumberField K := IsCyclotomicExtension.numberField {n} ℚ K
  have hn₂ : n ≠ 2 := fun heq ↦ h (heq ▸ Nat.prime_two.isPrimePow)
  have hnorm := hζ.norm_toInteger_sub_one_eq_one (by omega) (by
    intro p hp k heq
    cases k with
    | zero => simp at heq; omega
    | succ k => exact h ((isPrimePow_nat_iff n).2 ⟨p, k + 1, hp, Nat.succ_pos _, heq⟩))
  have hu : IsUnit (hζ.toInteger - 1) := by
    apply NumberField.isUnit_iff_norm.mpr
    rw [RingOfIntegers.coe_norm, ← Algebra.coe_norm_int, hnorm]
    simp
  simpa only [neg_sub] using hu.neg

end IsPrimitiveRoot
