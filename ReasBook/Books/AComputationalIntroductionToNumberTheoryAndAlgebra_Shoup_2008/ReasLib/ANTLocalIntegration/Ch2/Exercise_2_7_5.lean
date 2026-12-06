/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Exercise 2.7.5 (Shoup, Exercise 2.30): `n` never divides `2 ^ n - 1`

Source (Shoup, Exercise 2.30, attached to §2.7 "Euler's theorem and Fermat's little theorem"):
let `n` be an integer greater than `1`; show that `n` does not divide `2 ^ n - 1`.

Translation dictionary used below: `n` divides `2 ^ n - 1` is the divisibility statement
`n ∣ 2 ^ n - 1`; the residue-ring reading of "`2` is invertible modulo `n`" is the unit condition
`IsUnit (2 : ZMod n)`, matched against the coprimality predicate by `ZMod.isUnit_iff_coprime`; the
group-theoretic engine is `orderOf_dvd_card` on the unit group `(ZMod n)ˣ` together with
`orderOf_dvd_iff_pow_eq_one`.

The mathematical owner is the `ℕ` statement `not_dvd_two_pow_sub_one_of_one_lt`: for `1 < n` the
sign of `n` is irrelevant, since `n ∣ 2 ^ n - 1` forces `n ≤ 2 ^ n - 1` while `2 ^ n - 1` is
positive. The source's literal integer wording is recovered by the bridge
`int_not_dvd_two_pow_sub_one_of_one_lt`, and the shared modular core is the helper
`two_pow_sub_one_mod_eq_of_dvd`.

No declaration of this claim exists in mathlib, so the labeled entries are genuine new statements;
the residue-ring and unit-group tools above are the canonical bridge, not the root owner.
-/

public section

/-- Helper: the modular-arithmetic core of the exercise. If `n` divides `2 ^ n - 1`, then
`2 ^ n - 1` is congruent to `0` modulo `n`; equivalently `n ∣ 2 ^ n - 1` forces `2` to be a unit
modulo `n`, at which point `orderOf_dvd_card` on `(ZMod n)ˣ` together with
`orderOf_dvd_iff_pow_eq_one` and `Nat.not_coprime_iff_not_dvd` yield the contradiction. -/
lemma two_pow_sub_one_mod_eq_of_dvd (n : ℕ) [NeZero n] (h : n ∣ 2 ^ n - 1) :
    (2 ^ n - 1) % n = 0 := sorry

/-- Exercise 2.7.5 (Shoup, Exercise 2.30): if `n` is an integer greater than `1`, then `n` does
not divide `2 ^ n - 1`. Stated over `ℕ`; the literal integer form is
`int_not_dvd_two_pow_sub_one_of_one_lt`. -/
theorem not_dvd_two_pow_sub_one_of_one_lt (n : ℕ) (hn : 1 < n) : ¬ n ∣ 2 ^ n - 1 := sorry

/-- Bridge recovering the source's literal integer wording of Exercise 2.7.5: for `n : ℤ` with
`1 < n`, `n` does not divide `2 ^ n - 1` over `ℤ`. The exponentiation is `2 ^ n.toNat`, the
`ℤ`-reading of `2 ^ n` for the positive exponent `n > 1`; it reduces to the `ℕ` owner
`not_dvd_two_pow_sub_one_of_one_lt` through `Int.natCast_dvd` and `Int.natAbs_pow`. -/
theorem int_not_dvd_two_pow_sub_one_of_one_lt (n : ℤ) (hn : 1 < n) :
    ¬ n ∣ 2 ^ n.toNat - 1 := sorry
