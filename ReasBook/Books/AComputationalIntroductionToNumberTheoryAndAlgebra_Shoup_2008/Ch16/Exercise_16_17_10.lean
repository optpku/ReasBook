/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.EuclideanDomain.Defs

/-!
# `ℤ[√-2]` is a Euclidean domain

This file formalizes Exercise 16.17.10: the ring `ℤ[√-2]` of integers adjoined `√-2` is a
Euclidean domain with respect to the norm `N(a + b√-2) = a² + 2b²`.

The source ring `ℤ[√-2]` is mathlib's concrete carrier `Zsqrtd (-2)`; the source symbol `√-2` is
`Zsqrtd.sqrtd` and the source size function `N` is `Zsqrtd.norm`. As in the Gaussian-integer case
`ℤ[i]`, division rounds the two rational coordinates of the exact quotient in
`ℚ ⊗ ℤ[√-2]` to the nearest integer; the key bound is that the rounded-off error has
norm at most `1/2 · b`-size, because `d = -2` gives `|d| / 4 = 1/2 < 1`.
-/

open Zsqrtd

public section

namespace Ch16

/-- The square-root-of-`-2` element `√-2` in `ℤ[√-2]`, i.e. mathlib's `Zsqrtd.sqrtd`. -/
abbrev sqrtNegTwo : Zsqrtd (-2) :=
  Zsqrtd.sqrtd

/-- The source size function `N(a + b√-2) = a² + 2b²` is mathlib's `Zsqrtd.norm` at `d = -2`. -/
theorem sqrtNegTwo_norm_eq (z : Zsqrtd (-2)) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 :=
  sorry

/-- Euclidean division in `ℤ[√-2]`: the quotient of `a` by `b` rounds the two rational
coordinates `(a · star b).re / N b` and `-(a · star b).im / N b` of the exact quotient
`a * b⁻¹` in `ℚ(√-2)` to the nearest integer. -/
noncomputable def sqrtNegTwoDiv (a b : Zsqrtd (-2)) : Zsqrtd (-2) :=
  if b = 0 then 0
  else
    let n := ((b.norm.natAbs : ℚ))⁻¹
    ⟨round ((a * star b).re * n), round ((a * star b).im * n)⟩

/-- Euclidean remainder in `ℤ[√-2]`: `sqrtNegTwoMod a b = a - b * sqrtNegTwoDiv a b`, matching
the `remainder` field bound in `exercise_16_17_10_euclideanDomain`. -/
noncomputable def sqrtNegTwoMod (a b : Zsqrtd (-2)) : Zsqrtd (-2) :=
  a - b * sqrtNegTwoDiv a b

/-- The size comparison relation for the Euclidean algorithm on `ℤ[√-2]`, comparing
`N(a % b) < N(b)` via `Nat` absolute values. -/
noncomputable def sqrtNegTwoLt (a b : Zsqrtd (-2)) : Prop :=
  a.norm.natAbs < b.norm.natAbs

/-- `Exercise 16.17.10`: `ℤ[√-2]` is a Euclidean domain, with quotient and remainder given by
rounding the rational coordinates of the exact quotient and with the norm
`N(a + b√-2) = a² + 2b²` as size function. The division data are bound explicitly as
`quotient := sqrtNegTwoDiv`, `remainder := sqrtNegTwoMod`, and `r := sqrtNegTwoLt`; thus
`sqrtNegTwoDiv` and `sqrtNegTwoMod` supply the quotient and remainder data of this instance. -/
noncomputable instance exercise_16_17_10_euclideanDomain : EuclideanDomain (Zsqrtd (-2)) :=
  { Zsqrtd.commRing,
    Zsqrtd.nontrivial with
    quotient := sqrtNegTwoDiv
    remainder := sqrtNegTwoMod
    quotient_zero := sorry
    quotient_mul_add_remainder_eq := sorry
    r := sqrtNegTwoLt
    r_wellFounded := sorry
    remainder_lt := sorry
    mul_left_not_lt := sorry }

/-- `Exercise 16.17.10` (companion): the remainder `a % b`, i.e. the instance's
`EuclideanDomain.remainder a b`, strictly decreases the norm, so `N(a % b) < N(b)` for
`b ≠ 0`. Its proof must be the direct corollary of the instance's own
`EuclideanDomain.remainder_lt` field, instantiated at `a` and `b`. This theorem is not an
extra hypothesis of `exercise_16_17_10_euclideanDomain`. -/
theorem exercise_16_17_10_norm_remainder_lt (a : Zsqrtd (-2)) {b : Zsqrtd (-2)} (hb : b ≠ 0) :
    (a % b).norm.natAbs < b.norm.natAbs :=
  sorry


/-- Rounding in both coordinates of a/b has norm error at most 1/4+2/4. -/
theorem sqrtNegTwo_norm_remainder_le_three_quarters (a b : Zsqrtd (-2)) (hb : b ≠ 0) :
    4 * (sqrtNegTwoMod a b).norm ≤ 3 * b.norm := sorry

end Ch16
