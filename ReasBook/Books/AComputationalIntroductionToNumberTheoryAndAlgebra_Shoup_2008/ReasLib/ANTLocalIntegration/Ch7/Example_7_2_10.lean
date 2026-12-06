/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Remark_7_2_1

/-!
# Example 7.2.10: which residue rings `ZMod n` are integral domains

Shoup, §7.1.2 (source Example 7.19): for `n > 1`, the residue ring `ℤₙ` is an integral domain if
and only if `n` is prime. In particular, if `n` is composite, say `n = a * b` with
`1 < a < n` and `1 < b < n`, then the residue classes `[a]ₙ` and `[b]ₙ` are zero divisors:
`[a]ₙ * [b]ₙ = [0]ₙ` while `[a]ₙ ≠ [0]ₙ` and `[b]ₙ ≠ [0]ₙ`.

The source's `ℤₙ` is mathlib's `ZMod n`, `[a]ₙ` is the natural-number cast `(a : ZMod n)`, and
integral domains are mathlib's data-free `IsDomain`. The prime-to-domain direction is mathlib's
shipped `ZMod.instIsDomain`; the zero-divisor clause uses the §7.1.2 vocabulary
`Ch7.IsZeroDivisor` of `Ch7.Remark_7_2_1`.
-/

public section

namespace Ch7

/-- Example 7.2.10 (1): for `n > 1`, the residue ring `ZMod n` (the source's `ℤₙ`) is an integral
domain if and only if `n` is prime. The side condition `1 < n` is essential: `ZMod 0` is
isomorphic to `ℤ`, which is a domain, while `0` is not prime. -/
theorem example_7_2_10_zmod_isDomain_iff_prime (n : ℕ) (hn : 1 < n) :
    IsDomain (ZMod n) ↔ Nat.Prime n := sorry

/-- Example 7.2.10 (2a): if `n` is composite and `n = a * b` with `1 < a < n` and `1 < b < n`,
then the product of the residue classes `[a]ₙ` and `[b]ₙ` is `[0]ₙ` in `ZMod n`. -/
theorem example_7_2_10_zmod_composite_product_eq_zero (n a b : ℕ) [NeZero n] (hn : 1 < n)
    (hnp : ¬ Nat.Prime n) (h : n = a * b) (ha1 : 1 < a) (han : a < n) (hb1 : 1 < b)
    (hbn : b < n) :
    (a : ZMod n) * (b : ZMod n) = 0 := sorry

/-- Example 7.2.10 (2b): if `n` is composite and `n = a * b` with `1 < a < n` and `1 < b < n`,
then `[a]ₙ` is not `[0]ₙ` in `ZMod n`. -/
theorem example_7_2_10_zmod_composite_natCast_a_ne_zero (n a b : ℕ) [NeZero n] (hn : 1 < n)
    (hnp : ¬ Nat.Prime n) (h : n = a * b) (ha1 : 1 < a) (han : a < n) (hb1 : 1 < b)
    (hbn : b < n) :
    (a : ZMod n) ≠ 0 := sorry

/-- Example 7.2.10 (2c): if `n` is composite and `n = a * b` with `1 < a < n` and `1 < b < n`,
then `[b]ₙ` is not `[0]ₙ` in `ZMod n`. -/
theorem example_7_2_10_zmod_composite_natCast_b_ne_zero (n a b : ℕ) [NeZero n] (hn : 1 < n)
    (hnp : ¬ Nat.Prime n) (h : n = a * b) (ha1 : 1 < a) (han : a < n) (hb1 : 1 < b)
    (hbn : b < n) :
    (b : ZMod n) ≠ 0 := sorry

/-- Example 7.2.10 (2d): if `n` is composite and `n = a * b` with `1 < a < n` and `1 < b < n`,
then `[a]ₙ` is a zero divisor of `ZMod n` in the sense of `Ch7.IsZeroDivisor`, with the non-zero
annihilator `[b]ₙ`. -/
theorem example_7_2_10_zmod_composite_natCast_a_isZeroDivisor (n a b : ℕ) [NeZero n] (hn : 1 < n)
    (hnp : ¬ Nat.Prime n) (h : n = a * b) (ha1 : 1 < a) (han : a < n) (hb1 : 1 < b)
    (hbn : b < n) :
    IsZeroDivisor (a : ZMod n) := sorry

/-- Example 7.2.10 (2e): if `n` is composite and `n = a * b` with `1 < a < n` and `1 < b < n`,
then `[b]ₙ` is a zero divisor of `ZMod n` in the sense of `Ch7.IsZeroDivisor`, with the non-zero
annihilator `[a]ₙ`. -/
theorem example_7_2_10_zmod_composite_natCast_b_isZeroDivisor (n a b : ℕ) [NeZero n] (hn : 1 < n)
    (hnp : ¬ Nat.Prime n) (h : n = a * b) (ha1 : 1 < a) (han : a < n) (hb1 : 1 < b)
    (hbn : b < n) :
    IsZeroDivisor (b : ZMod n) := sorry

end Ch7

end

-- Canonical mathlib owners reused by Example 7.2.10, plus the source-facing bridge declarations.
#check @ZMod.instIsDomain
#check @ZMod.instField
#check @ZMod.natCast_eq_zero_iff
#check @ZMod.natCast_self
#check @ZMod.nontrivial_iff
#check @isDomain_iff_noZeroDivisors_and_nontrivial
#check @Ch7.IsZeroDivisor
#check @Ch7.remark_7_2_1_not_isZeroDivisor
#check @Ch7.remark_7_2_1_not_isZeroDivisor_iff
#check @Ch7.example_7_2_10_zmod_isDomain_iff_prime
#check @Ch7.example_7_2_10_zmod_composite_product_eq_zero
#check @Ch7.example_7_2_10_zmod_composite_natCast_a_ne_zero
#check @Ch7.example_7_2_10_zmod_composite_natCast_b_ne_zero
#check @Ch7.example_7_2_10_zmod_composite_natCast_a_isZeroDivisor
#check @Ch7.example_7_2_10_zmod_composite_natCast_b_isZeroDivisor
