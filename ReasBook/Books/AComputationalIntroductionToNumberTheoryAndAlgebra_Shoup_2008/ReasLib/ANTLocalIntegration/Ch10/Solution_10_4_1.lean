/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-!
# Solution 10.4.1 (source §10.4): the `n = pq` reduction to a quadratic in `p`

Source (Shoup, §10.4, start of the converse direction). The section shows that factoring `n` and
computing `φ(n)` are equivalent, and begins the harder direction with the special case where

`n = p * q`  for distinct primes `p`, `q`.

Given `n` and `φ(n)`, the two equations in the unknowns `p`, `q`,

`n = p * q`  and  `φ(n) = (p - 1) * (q - 1)`,

reduce — after substituting `n / p` for `q` in the second equation and simplifying — to the single
quadratic

`p ^ 2 + (φ(n) - n - 1) * p + n = 0`,

which the source then solves with the quadratic formula.

The formal owner of the induced quadratic is `Ch10.totientReduction`: it packages the quadratic
`X ^ 2 + (φn - n - 1) * X + n` over `ℤ` induced by the pair `(n, φn)` with the shared linear
coefficient `φn - n - 1`, whose discriminant `(φn - n - 1) ^ 2 - 4 * n` that both roots reuse is
canonical mathlib `discrim 1 (φn - n - 1) n`. Its three coefficient lemmas expose the structure of
the quadratic without unfolding.

The source-facing clause — `p` is a root of this quadratic when `n = p * q` — is the integer
identity `Ch10.sq_add_totient_sub_sub_one_mul_add_self_eq_zero_int`, stated over `ℤ` so that the
coefficient `φ(n) - n - 1` is an exact integer difference (the exact form the downstream
discriminant `(φ(n) - n - 1) ^ 2 - 4 * n` needs); this is the single main labeled entry. Its
companion `Ch10.natCoeff_truncation` records the honest `ℕ` behaviour of that coefficient, which
is a *truncated* subtraction: `φ(p * q) - p * q - 1` is `0` for `p, q` distinct primes, so the
naive `ℕ` reading of the display collapses to `p ^ 2 + p * q` and is not the source's equation.

The `φ` computation `φ(p * q) = (p - 1) * (q - 1)` and the "solved using the quadratic formula"
step are canonical mathlib results — `Nat.totient_mul` / `Nat.totient_prime` and
  `discrim` / `quadratic_eq_zero_iff` — and are recorded by the trailing `#check` block rather than
restated.

-/

@[expose] public section

namespace Ch10

open Polynomial

/-- The quadratic in the candidate factor induced by a pair `(n, φn)`:
`X ↦ X ^ 2 + (φn - n - 1) * X + n`, as a polynomial over `ℤ`. Its linear coefficient is the
source's `φ(n) - n - 1` and its discriminant is `(φn - n - 1) ^ 2 - 4 * n`, the quantity reused by
the downstream quadratic-formula step. Under the source hypotheses `n = p * q` with distinct
primes `p`, `q`, the number `p` is a root (see
`Ch10.sq_add_totient_sub_sub_one_mul_add_self_eq_zero_int`). -/
noncomputable def totientReduction (n : ℕ) (φn : ℤ) : Polynomial ℤ :=
  X ^ 2 + C (φn - (n : ℤ) - 1) * X + C (n : ℤ)

/-- Coefficient companion for `Ch10.totientReduction`: the leading coefficient of
`X ^ 2 + (φn - n - 1) * X + n` is `1`. -/
theorem totientReduction_coeff_sq (n : ℕ) (φn : ℤ) :
    (totientReduction n φn).coeff 2 = 1 := by
  simp only [totientReduction, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
  simp

/-- Coefficient companion for `Ch10.totientReduction`: the linear coefficient of
`X ^ 2 + (φn - n - 1) * X + n` is `φn - n - 1`, the source's `φ(n) - n - 1`. -/
theorem totientReduction_coeff_lin (n : ℕ) (φn : ℤ) :
    (totientReduction n φn).coeff 1 = φn - (n : ℤ) - 1 := by
  simp only [totientReduction, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
  simp

/-- Coefficient companion for `Ch10.totientReduction`: the constant coefficient of
`X ^ 2 + (φn - n - 1) * X + n` is `n`. -/
theorem totientReduction_coeff_const (n : ℕ) (φn : ℤ) :
    (totientReduction n φn).coeff 0 = (n : ℤ) := by
  simp only [totientReduction, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
  simp

/-- Solution 10.4.1. The source's reduction in its faithful integer form: for distinct primes
`p`, `q`, the two equations `n = p * q` and `φ(n) = (p - 1) * (q - 1)`, after substituting `n / p`
for `q` and clearing the denominator `p`, yield the displayed quadratic
`p ^ 2 + (φ(n) - n - 1) * p + n = 0` — i.e. `p` is a root of
`Ch10.totientReduction (p * q) (φ(p * q))` — with the coefficient `φ(n) - n - 1` read in `ℤ` so
that it is an exact integer difference rather than a truncated `ℕ` subtraction. -/
theorem sq_add_totient_sub_sub_one_mul_add_self_eq_zero_int (p q : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    (p : ℤ) ^ 2 + (((p * q).totient : ℤ) - (p : ℤ) * (q : ℤ) - 1) * (p : ℤ)
      + (p : ℤ) * (q : ℤ) = 0 := by
  have hcop : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr (fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq,
    Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
  ring

-- The statement keeps the source hypotheses, while the natural-number truncation is general.
set_option linter.unusedVariables false in
/-- Truncation of the source's linear coefficient in `ℕ`. For distinct primes `p`, `q` the exact
coefficient `φ(p * q) - p * q - 1` equals `-(p + q)`, so its `ℕ` reading
`(p * q).totient - p * q - 1` truncates to `0`; the naive `ℕ` value of the source display therefore
collapses to `p ^ 2 + p * q`, a nonzero number, and is *not* the source's equation. The faithful
equation is the `ℤ` identity `Ch10.sq_add_totient_sub_sub_one_mul_add_self_eq_zero_int`. -/
theorem natCoeff_truncation (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    p ^ 2 + ((p * q).totient - (p * q) - 1) * p + (p * q) = p ^ 2 + p * q := by
  simp [Nat.sub_eq_zero_of_le (Nat.totient_le (p * q))]

end Ch10

-- Canonical mathlib owners of the source steps: `φ(p * q) = (p - 1) * (q - 1)` via
-- `Nat.totient_mul` / `Nat.totient_prime`, and the quadratic-formula solving of
-- `p ^ 2 + (φ(n) - n - 1) * p + n = 0` via `discrim` / `quadratic_eq_zero_iff`.
#check @Nat.totient_mul
#check @Nat.totient_prime
#check @Nat.prime_dvd_prime_iff_eq
#check @Nat.Prime.coprime_iff_not_dvd
#check @discrim
#check @quadratic_eq_zero_iff
