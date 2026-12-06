/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Defs

/-!
# Remark 5.1.3

Recalling that `ν_p(n)` denotes the power to which a prime `p` divides an integer `n`, we continue
with the following observation.

This item introduces no new mathematical object: `ν_p` is the `p`-adic valuation of `n`, the
exponent of `p` in the prime factorization of `n`. Mathlib owns it as `padicValNat p n` on `ℕ` and
`padicValInt p n` on `ℤ`; the dictionary between the "power to which `p` divides `n`" reading and
the factorization exponent is `Nat.factorization_def`. It is the notion consumed by the §5.1
results that follow, notably `ν_p(n!) = ∑_{k ≥ 1} ⌊n / p ^ k⌋`.

The labelled entry below records the canonical owners through `#check`, and states the recalling
identity itself as a source-faithful theorem over those owners.
-/

-- Remark 5.1.3: canonical owners of `ν_p(n)`, the power to which a prime `p` divides an integer
-- `n`: `padicValNat` on `ℕ` and `padicValInt` on `ℤ`, with `Nat.factorization_def` giving the
-- exponent of `p` in `n.factorization` and the divisibility lemmas below. These are library facts,
-- not new data.
#check padicValNat
#check padicValInt
#check Nat.factorization_def
#check padicValNat_def
#check padicValNat.eq_zero_of_not_dvd
#check dvd_iff_padicValNat_ne_zero

/-- Remark 5.1.3 (1): the number `ν_p(n)` — the power to which a prime `p` divides an integer `n` — is
the exponent of `p` in the prime factorization of `n`, i.e. it is mathlib's `p`-adic valuation
`padicValNat p n`, here recorded for a natural number `n`. -/
public theorem padicValNat_eq_factorization (p n : ℕ) (hp : p.Prime) :
    padicValNat p n = n.factorization p := sorry

/-- Remark 5.1.3 (2): for a nonzero integer `n`, the power `ν_p(n)` to which a prime `p` divides `n`
is zero exactly when `p` does not divide `n`; stated over `ℤ` using mathlib's `p`-adic valuation
`padicValInt`, which matches the source's "divides an integer `n`". The side condition `z ≠ 0` mirrors
the source's domain for `ν_p` on integers (`ν_p(0)` is defined separately), and is needed since
`(p : ℤ) ∣ 0` while `padicValInt p 0 = 0`. -/
public theorem padicValInt_eq_zero_iff_not_dvd (p : ℕ) (z : ℤ) (hp : p.Prime) (hz : z ≠ 0) :
    padicValInt p z = 0 ↔ ¬ (p : ℤ) ∣ z := sorry
