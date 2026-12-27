/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Data.Int.Notation

@[expose] public section

/-- The integer `D_m` attached to `m : ℤ`: it is `m` when `m ≡ 1 (mod 4)` and `4 * m` when
`m ≡ 2, 3 (mod 4)`. For squarefree `m ≠ 1` this is the discriminant of `ℚ(√m)`. -/
def quadraticDiscriminant (m : ℤ) : ℤ := if m % 4 = 1 then m else 4 * m

/-- Unfolding of `quadraticDiscriminant`: it is `m` when `m % 4 = 1` and `4 * m` otherwise. -/
theorem quadraticDiscriminant_def (m : ℤ) :
    quadraticDiscriminant m = if m % 4 = 1 then m else 4 * m := rfl

/-- The case `m ≡ 1 (mod 4)`: the discriminant of `ℚ(√m)` is then `m` itself,
`quadraticDiscriminant m = m`. -/
theorem quadraticDiscriminant_of_mod_four_eq_one {m : ℤ} (h : m % 4 = 1) :
    quadraticDiscriminant m = m := by simp [quadraticDiscriminant, h]

/-- The case `m ≡ 2, 3 (mod 4)`: the discriminant of `ℚ(√m)` is then `4 * m`,
`quadraticDiscriminant m = 4 * m`. -/
theorem quadraticDiscriminant_of_mod_four_ne_one {m : ℤ} (h : m % 4 ≠ 1) :
    quadraticDiscriminant m = 4 * m := by simp [quadraticDiscriminant, h]
