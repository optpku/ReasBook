/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.PowCongruence

/-!
# Lemma 7.7.1: lifting a congruence modulo `p ^ e` to the `p`-th powers modulo `p ^ (e + 1)`

Shoup, Lemma 7.30 (§7.5 The structure of `ZMod nˣ`). Let `p` be a prime. For every positive
integer `e`, if `a ≡ b (mod p ^ e)` then `a ^ p ≡ b ^ p (mod p ^ (e + 1))`.

The reusable congruence-lifting statements live in `ReasLib.NumberTheory.PowCongruence`. The
source congruence is expressed as equality of residue classes in `ZMod (p ^ e)` and
`ZMod (p ^ (e + 1))`, with `(p : ℤ) ^ e ∣ b - a` the equivalent integer-divisibility phrasing
used in the source proof. The canonical bridge is `ZMod.intCast_eq_intCast_iff_dvd_sub`.
-/

public section

/- Lemma 7.7.1. Let `p` be a prime and `e` a positive integer. If `a ≡ b (mod p ^ e)`, then
`a ^ p ≡ b ^ p (mod p ^ (e + 1))`. -/
#check (PowCongruence.cast_pow_eq_of_cast_eq :
  ∀ (p e : ℕ), p.Prime → 1 ≤ e → ∀ a b : ℤ,
    (a : ZMod (p ^ e)) = (b : ZMod (p ^ e)) →
      ((a : ZMod (p ^ (e + 1))) ^ p) = ((b : ZMod (p ^ (e + 1))) ^ p))

-- The integer-divisibility form: `p ^ e ∣ b - a` implies `p ^ (e + 1) ∣ b ^ p - a ^ p`.
#check (PowCongruence.pow_dvd_pow_sub_pow :
  ∀ (p e : ℕ) (a b : ℤ), 1 ≤ e → (p : ℤ) ^ e ∣ b - a → (p : ℤ) ^ (e + 1) ∣ b ^ p - a ^ p)

-- The canonical bridge between equality of residue classes modulo `c` and divisibility of the
-- difference by `c`.
#check (ZMod.intCast_eq_intCast_iff_dvd_sub :
  ∀ (a b : ℤ) (c : ℕ), (a : ZMod c) = (b : ZMod c) ↔ (c : ℤ) ∣ b - a)

end
