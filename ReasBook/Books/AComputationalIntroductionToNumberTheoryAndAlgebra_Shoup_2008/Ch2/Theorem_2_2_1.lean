/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

public section

/-!
# Congruence modulo `n` is an equivalence relation

Theorem 2.2. Let `n` be a positive integer. For all `a, b, c ∈ ℤ`:

(i) `a ≡ a (mod n)`;
(ii) `a ≡ b (mod n)` implies `b ≡ a (mod n)`;
(iii) `a ≡ b (mod n)` and `b ≡ c (mod n)` imply `a ≡ c (mod n)`.

The pipeline label kept here verbatim is `Theorem 2.2.1`. Congruence is the canonical mathlib
relation `Int.ModEq n a b`, written `a ≡ b [ZMOD n]`. The three laws are exactly the canonical
lemmas `Int.ModEq.refl`, `Int.ModEq.symm` and `Int.ModEq.trans`, which are valid for every integer
modulus; the source's positivity hypothesis `0 < n` is not needed for these laws. The examples
below specialize to the positive modulus `n = 7`.
-/

/- Theorem 2.2.1: for every integer modulus `n` and integers `a b c`, the congruence relation
`a ≡ b [ZMOD n]` is reflexive, symmetric and transitive. -/
#check (@Int.ModEq.refl : ∀ {n : ℤ} (a : ℤ), a ≡ a [ZMOD n])
#check (@Int.ModEq.symm :
  ∀ {n : ℤ} {a b : ℤ}, a ≡ b [ZMOD n] → b ≡ a [ZMOD n])
#check (@Int.ModEq.trans :
  ∀ {n : ℤ} {a b c : ℤ}, a ≡ b [ZMOD n] → b ≡ c [ZMOD n] → a ≡ c [ZMOD n])

-- Concrete forms of the three clauses with the positive modulus `7`: `7 ∣ 24 - 24`,
-- `7 ∣ 10 - 24` and the chain `10 ≡ 24 ≡ 3 (mod 7)`.
example : (24 : ℤ) ≡ 24 [ZMOD 7] :=
  Int.ModEq.refl 24

example : (24 : ℤ) ≡ 10 [ZMOD 7] :=
  Int.ModEq.symm (by decide : (10 : ℤ) ≡ 24 [ZMOD 7])

example : (10 : ℤ) ≡ 3 [ZMOD 7] :=
  Int.ModEq.trans (by decide : (10 : ℤ) ≡ 24 [ZMOD 7])
    (by decide : (24 : ℤ) ≡ 3 [ZMOD 7])
