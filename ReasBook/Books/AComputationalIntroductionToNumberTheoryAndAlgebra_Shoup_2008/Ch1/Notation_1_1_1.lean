/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring

public section

/-!
# Notation 1.1.1: floors and ceilings

The floor and ceiling maps are the canonical maps `Int.floor : ℝ → ℤ` and
`Int.ceil : ℝ → ℤ`. For `x : ℝ` and `m : ℤ`, the greatest-integer,
smallest-integer, interval, and fractional-part characterizations are supplied
by the canonical Mathlib lemmas below.

This entry recalls these notions, so it is recorded as a labeled `#check`
block at the `ℝ`-level rather than as new declarations.
-/

/-
Notation 1.1.1

Floors and ceilings are functions `ℝ → ℤ`. For `x : ℝ`, `⌊x⌋` is the greatest
integer `m ≤ x`, equivalently the unique integer `m` with `m ≤ x < m + 1`,
equivalently `x = m + ε` for some `ε ∈ [0,1)`. Dually, `⌈x⌉` is the smallest
integer `x ≤ m`, equivalently the unique integer `m` with `m - 1 < x ≤ m`,
equivalently `x = m - ε` for some `ε ∈ [0,1)`.
-/

#check (Int.floor : ℝ → ℤ)
#check (Int.ceil : ℝ → ℤ)
#check ((fun (m : ℤ) (x : ℝ) => Int.le_floor (z := m) (a := x)) :
  ∀ (m : ℤ) (x : ℝ), m ≤ ⌊x⌋ ↔ (m : ℝ) ≤ x)
#check (Int.floor_le : ∀ x : ℝ, (⌊x⌋ : ℝ) ≤ x)
#check ((fun (x : ℝ) (m : ℤ) => Int.floor_eq_iff (a := x) (z := m)) :
  ∀ (x : ℝ) (m : ℤ), ⌊x⌋ = m ↔ (m : ℝ) ≤ x ∧ x < (m : ℝ) + 1)
#check (Int.floor_add_fract : ∀ x : ℝ, (⌊x⌋ : ℝ) + Int.fract x = x)
#check (Int.fract_nonneg : ∀ x : ℝ, 0 ≤ Int.fract x)
#check (Int.fract_lt_one : ∀ x : ℝ, Int.fract x < 1)
#check ((fun (x : ℝ) (m : ℤ) => Int.ceil_le (a := x) (z := m)) :
  ∀ (x : ℝ) (m : ℤ), ⌈x⌉ ≤ m ↔ x ≤ (m : ℝ))
#check (Int.le_ceil : ∀ x : ℝ, x ≤ (⌈x⌉ : ℝ))
#check ((fun (x : ℝ) (m : ℤ) => Int.ceil_eq_iff (a := x) (z := m)) :
  ∀ (x : ℝ) (m : ℤ), ⌈x⌉ = m ↔ (m : ℝ) - 1 < x ∧ x ≤ (m : ℝ))
#check ((fun (x : ℝ) (m : ℤ) => Int.lt_ceil (a := x) (z := m)) :
  ∀ (x : ℝ) (m : ℤ), m < ⌈x⌉ ↔ (m : ℝ) < x)
