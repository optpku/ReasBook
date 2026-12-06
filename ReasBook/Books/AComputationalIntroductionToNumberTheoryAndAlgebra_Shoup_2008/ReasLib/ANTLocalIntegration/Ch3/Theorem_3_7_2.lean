/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.DivMod

/-!
# Theorem 3.7.2 (book label `Theorem 3.2`): the two-sided digit estimate
# `⌊x/y⌋ ≤ ⌊x'/y'⌋ ≤ ⌊x/y⌋ + 2`

Source §3.3.4 "Division with remainder" (item `Theorem 3.7.2`, whose printed book label is
**Theorem 3.2**). For integers `x, y` written in normalized high-order form against a power of two,

`0 ≤ x = x' * 2 ^ n + s`, `0 < y = y' * 2 ^ n + t` with `0 ≤ s < 2 ^ n`, `0 ≤ t < 2 ^ n`, `n ≥ 0`,

and with the side condition `2 * y' ≥ x / y`, one has

`⌊x / y⌋ ≤ ⌊x' / y'⌋ ≤ ⌊x / y⌋ + 2`.

Notation bridge to Lean/mathlib:

* the source's floor quotient `⌊·/·⌋` is `Int.ediv`, the Lean operator `x / y` on `ℤ` (which agrees
  with `Int.fdiv`); this matches the chapter convention recorded in `Ch3/Exercise_3_7_12.lean` and
  `Ch3/Notation_3_4_2_QuoRem.lean`;
* the source's `2 ^ n` is the integer power `(2 : ℤ) ^ n`;
* the side condition `2 * y' ≥ x / y` is the ordinary rational inequality; it is stated faithfully
  over `ℤ` in cleared (fraction-free) form as `x ≤ 2 * y' * y`.

The single source display has two inequalities, proved separately in the source; they are exposed
as the primary two-sided statement `Ch3.ediv_highOrderDigit_bounds` together with the atomic clause
lemmas `Ch3.ediv_highOrderDigit_lower` and `Ch3.ediv_highOrderDigit_upper`.
-/

-- Theorem 3.2: the canonical floor-quotient API on `ℤ` used to state `⌊·/·⌋`, and the order
-- bridges and associativity identities that the source's estimate composes.
#check @Int.ediv
#check @Int.ediv_le_iff_le_mul
#check @Int.le_ediv_iff_mul_le
#check @Int.ediv_le_ediv
#check @Int.mul_ediv_assoc
#check @Int.ediv_mul_le

namespace Ch3

public section

/-- Theorem 3.7.2 (1) (book label `Theorem 3.2`): for integers `x, y` with `0 ≤ x`, `0 < y`,
high-order decompositions
`x = x' * 2 ^ n + s` and `y = y' * 2 ^ n + t` where `0 ≤ s < 2 ^ n` and `0 ≤ t < 2 ^ n`, and side
condition `2 * y' ≥ x / y` (stated fraction-free as `x ≤ 2 * y' * y`), the floor quotients satisfy
`⌊x / y⌋ ≤ ⌊x' / y'⌋ ≤ ⌊x / y⌋ + 2`, using `Int.ediv` for `⌊·/·⌋`.

This owner packages the source's two separately-proved inequalities; clause (1) is the lower bound
`⌊x / y⌋ ≤ ⌊x' / y'⌋` (`Ch3.ediv_highOrderDigit_lower`) and clause (2) the upper bound
`⌊x' / y'⌋ ≤ ⌊x / y⌋ + 2` (`Ch3.ediv_highOrderDigit_upper`). -/
theorem ediv_highOrderDigit_bounds (x y x' y' s t : ℤ) (n : ℕ)
    (hx : 0 ≤ x) (hxdecomp : x = x' * 2 ^ n + s) (hxs : 0 ≤ s) (hxs2 : s < 2 ^ n)
    (hy : 0 < y) (hy' : 0 < y') (hydecomp : y = y' * 2 ^ n + t) (hyt : 0 ≤ t) (hyt2 : t < 2 ^ n)
    (h2y' : x ≤ 2 * y' * y) :
    x / y ≤ x' / y' ∧ x' / y' ≤ x / y + 2 :=
  by
    let B : ℤ := 2 ^ n
    let q : ℤ := x / y
    have hB : 0 < B := Int.pow_pos (by decide)
    have hq : 0 ≤ q := Int.ediv_nonneg hx (Int.le_of_lt hy)
    have hxform : x = x' * B + s := hxdecomp
    have hyform : y = y' * B + t := hydecomp
    have hs : s < B := hxs2
    have ht : t < B := hyt2
    have hxlo : x' * B ≤ x := by omega
    have hxhi : x < (x' + 1) * B := by
      rw [Int.add_mul, Int.one_mul]
      omega
    have hylo : y' * B ≤ y := by omega
    have hyhi : y < (y' + 1) * B := by
      rw [Int.add_mul, Int.one_mul]
      omega
    change q ≤ x' / y' ∧ x' / y' ≤ q + 2
    constructor
    · apply (Int.le_ediv_iff_mul_le hy').2
      have hscaled : (q * y') * B < (x' + 1) * B := calc
        (q * y') * B = q * (y' * B) := Int.mul_assoc q y' B
        _ ≤ q * y := Int.mul_le_mul_of_nonneg_left hylo hq
        _ ≤ x := Int.ediv_mul_le x (Int.ne_of_gt hy)
        _ < (x' + 1) * B := hxhi
      have hlt := Int.lt_of_mul_lt_mul_right hscaled (Int.le_of_lt hB)
      omega
    · have hqle : q ≤ 2 * y' := Int.ediv_le_of_le_mul hy h2y'
      have hupper : x < ((q + 3) * y') * B := by
        by_cases hqsmall : q < 2 * y'
        · have hstep : (q + 1) * (y' + 1) ≤ (q + 3) * y' := by
            simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
            omega
          calc
            x < (q + 1) * y := Int.lt_mul_of_ediv_lt hy (by omega)
            _ < (q + 1) * ((y' + 1) * B) := Int.mul_lt_mul_of_pos_left hyhi (by omega)
            _ = ((q + 1) * (y' + 1)) * B := (Int.mul_assoc _ _ _).symm
            _ ≤ ((q + 3) * y') * B := Int.mul_le_mul_of_nonneg_right hstep (Int.le_of_lt hB)
        · have hqeq : q = 2 * y' := by omega
          have hstep : q * (y' + 1) ≤ (q + 3) * y' := by
            simp only [Int.mul_add, Int.add_mul, Int.mul_one]
            omega
          calc
            x ≤ q * y := by simpa only [hqeq] using h2y'
            _ < q * ((y' + 1) * B) := Int.mul_lt_mul_of_pos_left hyhi (by omega)
            _ = (q * (y' + 1)) * B := (Int.mul_assoc _ _ _).symm
            _ ≤ ((q + 3) * y') * B := Int.mul_le_mul_of_nonneg_right hstep (Int.le_of_lt hB)
      have hscaled := Int.lt_of_le_of_lt hxlo hupper
      have hx' := Int.lt_of_mul_lt_mul_right hscaled (Int.le_of_lt hB)
      have hdiv := (Int.ediv_lt_iff_lt_mul hy').2 hx'
      omega

/-- Theorem 3.7.2 (2): the first (lower) inequality `⌊x / y⌋ ≤ ⌊x' / y'⌋` of the digit estimate,
under the same high-order normalization hypotheses. -/
theorem ediv_highOrderDigit_lower (x y x' y' s t : ℤ) (n : ℕ)
    (hx : 0 ≤ x) (hxdecomp : x = x' * 2 ^ n + s) (hxs : 0 ≤ s) (hxs2 : s < 2 ^ n)
    (hy : 0 < y) (hy' : 0 < y') (hydecomp : y = y' * 2 ^ n + t) (hyt : 0 ≤ t) (hyt2 : t < 2 ^ n)
    (h2y' : x ≤ 2 * y' * y) :
    x / y ≤ x' / y' :=
  (ediv_highOrderDigit_bounds x y x' y' s t n
    hx hxdecomp hxs hxs2 hy hy' hydecomp hyt hyt2 h2y').1

/-- Theorem 3.7.2 (3): the second (upper) inequality `⌊x' / y'⌋ ≤ ⌊x / y⌋ + 2` of the digit
estimate, under the same high-order normalization hypotheses. -/
theorem ediv_highOrderDigit_upper (x y x' y' s t : ℤ) (n : ℕ)
    (hx : 0 ≤ x) (hxdecomp : x = x' * 2 ^ n + s) (hxs : 0 ≤ s) (hxs2 : s < 2 ^ n)
    (hy : 0 < y) (hy' : 0 < y') (hydecomp : y = y' * 2 ^ n + t) (hyt : 0 ≤ t) (hyt2 : t < 2 ^ n)
    (h2y' : x ≤ 2 * y' * y) :
    x' / y' ≤ x / y + 2 :=
  (ediv_highOrderDigit_bounds x y x' y' s t n
        hx hxdecomp hxs hxs2 hy hy' hydecomp hyt hyt2 h2y').2

-- Theorem 3.2: the labeled two-sided statement and its two atomic clause lemmas.
#check Ch3.ediv_highOrderDigit_bounds
#check Ch3.ediv_highOrderDigit_lower
#check Ch3.ediv_highOrderDigit_upper

end

end Ch3
