/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

@[expose] public section

namespace Int

def oddTwist (n : ℤ) : ℤ := (negOnePow ((n - 1) / 2) : ℤ) * n

theorem oddTwist_def (n : ℤ) : oddTwist n = (negOnePow ((n - 1) / 2) : ℤ) * n := rfl

/-- The branch `n ≡ 1 (mod 4)`: the associate of `n` congruent to `1` modulo `4` is `n` itself,
`oddTwist n = n`. -/
theorem oddTwist_eq_self_of_mod_four_eq_one {n : ℤ} (hn : n % 4 = 1) : oddTwist n = n := by
  rw [oddTwist, negOnePow_even _ ⟨(n-1)/4,by omega⟩]
  simp

/-- The branch `n ≡ 3 (mod 4)`: the associate of `n` congruent to `1` modulo `4` is `-n`,
`oddTwist n = -n`. -/
theorem oddTwist_eq_neg_of_mod_four_eq_three {n : ℤ} (hn : n % 4 = 3) : oddTwist n = -n := by
  rw [oddTwist, negOnePow_odd _ ⟨(n-1)/4,by omega⟩]
  simp

/-- The defining property of the notation: for odd `n`, the integer `oddTwist n` is the associate
of `n` congruent to `1` modulo `4`, `oddTwist n % 4 = 1`. -/
theorem oddTwist_mod_four {n : ℤ} (hn : Odd n) : oddTwist n % 4 = 1 := by
    have hm : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨k,hk⟩ := hn; omega
    rcases hm with h|h
    · rw [oddTwist_eq_self_of_mod_four_eq_one h]; exact h
    · rw [oddTwist_eq_neg_of_mod_four_eq_three h]; omega

/-- `oddTwist` preserves oddness, so `n*` may be twisted again; for odd `n` also `n*` is odd. -/
theorem oddTwist_odd {n : ℤ} (hn : Odd n) : Odd (oddTwist n) := by
  have h := oddTwist_mod_four hn
  exact ⟨oddTwist n/2,by omega⟩

/-- For every `n`, the construction only changes the sign: `oddTwist n = n` or
`oddTwist n = -n`. -/
theorem oddTwist_eq_self_or_eq_neg (n : ℤ) : oddTwist n = n ∨ oddTwist n = -n := by
  rcases Int.units_eq_one_or (negOnePow ((n-1)/2)) with h|h <;> simp [oddTwist,h]

/-- Specification of the notation for odd `n`: `m = oddTwist n` if and only if `m = ±n` and
`m ≡ 1 (mod 4)`. Thus `oddTwist n` is the unique associate of an odd `n` that is congruent to `1`
modulo `4`. -/
theorem oddTwist_eq_iff {n m : ℤ} (hn : Odd n) :
    oddTwist n = m ↔ (m = n ∨ m = -n) ∧ m % 4 = 1 := by
  constructor
  · rintro rfl
    exact ⟨oddTwist_eq_self_or_eq_neg n, oddTwist_mod_four hn⟩
  · rintro ⟨h,hm⟩
    obtain ht | ht := oddTwist_eq_self_or_eq_neg n
    all_goals have hmod := oddTwist_mod_four hn
    all_goals obtain hm' | hm' := h <;> omega

/-- The construction only changes the sign, so `oddTwist` does not change the absolute value:
`(oddTwist n).natAbs = n.natAbs`. -/
theorem oddTwist_natAbs (n : ℤ) : (oddTwist n).natAbs = n.natAbs := by
  rcases oddTwist_eq_self_or_eq_neg n with h|h <;> simp [h]

/-- For odd `n` the notation is idempotent: `oddTwist (oddTwist n) = oddTwist n`, since the
associate congruent to `1` modulo `4` is already normalized. -/
theorem oddTwist_idem {n : ℤ} (hn : Odd n) : oddTwist (oddTwist n) = oddTwist n := oddTwist_eq_self_of_mod_four_eq_one (oddTwist_mod_four hn)

/-- The sign factor is a unit, hence `oddTwist n = 0` if and only if `n = 0`. -/
theorem oddTwist_eq_zero_iff (n : ℤ) : oddTwist n = 0 ↔ n = 0 := by
  rcases oddTwist_eq_self_or_eq_neg n with h|h <;> simp [h]

/-- Bridge to mathlib's quadratic character: for odd `n` the sign factor of `oddTwist` is
`ZMod.χ₄`, i.e. `oddTwist n = ZMod.χ₄ (n : ZMod 4) * n`. -/
theorem oddTwist_eq_chi₄_mul {n : ℤ} (hn : Odd n) :
    oddTwist n = ZMod.χ₄ (n : ZMod 4) * n := by
    have hm : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨k,hk⟩ := hn; omega
    rcases hm with h|h
    · rw [oddTwist_eq_self_of_mod_four_eq_one h, ZMod.χ₄_int_one_mod_four h, one_mul]
    · rw [oddTwist_eq_neg_of_mod_four_eq_three h, ZMod.χ₄_int_three_mod_four h, neg_one_mul]

/-- Canonical example in the class `3 mod 4`: `3* = -3`. -/
theorem oddTwist_three : oddTwist 3 = -3 := oddTwist_eq_neg_of_mod_four_eq_three (by decide)

/-- Canonical example in the class `1 mod 4`: `5* = 5`. -/
theorem oddTwist_five : oddTwist 5 = 5 := oddTwist_eq_self_of_mod_four_eq_one (by decide)

end Int
