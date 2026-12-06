/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic

public section

/-!
# Theorem 7.2.5 (source Theorem 7.7): the cardinality of a finite field is a prime power

Shoup, §7.1.2 Zero divisors and integral domains, rendered in the source prose as
"Theorem 7.7":

> Theorem 7.7. Every finite field `F` must be of cardinality `p ^ w`, where `p` is prime,
> `w` is a positive integer, and `p` is the characteristic of `F`.

"`F` is finite" is the canonical mathlib interface `[Fintype F]`, "`F` is a field" is
`[Field F]`, "`p` is the characteristic of `F`" is `[CharP F p]`, and "`w` is a positive
integer" is `w : ℕ+`. The assertion itself is mathlib's `FiniteField.card`, which derives
primality of `p` from `[CharP F p]` via `CharP.char_is_prime`. Hence the source-facing entry
below is a thin bridge re-exposing the canonical theorem in the source's quantifier order,
and the following typed check records the canonical form.
-/

universe u

/- Theorem 7.2.5 (source Theorem 7.7). Every finite field `F` has cardinality `p ^ w`, where
`p` is prime, `w` is a positive integer, and `p` is the characteristic of `F`. -/
#check (FiniteField.card :
  ∀ (K : Type u) [Field K] [Fintype K], ∀ (p : ℕ) [CharP K p],
    ∃ w : ℕ+, Nat.Prime p ∧ Fintype.card K = p ^ (w : ℕ))
