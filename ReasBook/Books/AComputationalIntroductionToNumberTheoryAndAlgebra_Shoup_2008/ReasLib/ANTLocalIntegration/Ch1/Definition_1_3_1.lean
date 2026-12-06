/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Definition 1.3.1: the `p`-adic valuation of a non-zero integer

For each prime `p` the book defines the function `ν_p`, mapping non-zero integers to non-negative
integers, by: for every integer `n ≠ 0`, if `n = p ^ e * m` with `p ∤ m`, then `ν_p n := e`. It then
writes the prime factorization of `n` as `n = ± ∏_p p ^ (ν_p n)`, the product over all primes `p`;
this is syntactically infinite but all but finitely many of its terms are `1`.

The book's `ν_p` on non-zero integers is mathlib's `padicValInt p : ℤ → ℕ`, whose value is the
exponent of `p` in `n.natAbs`, and the natural-number counterpart is `padicValNat p : ℕ → ℕ`. The
"`p ∤ m` ⟹ `ν_p n = e`" defining clause is the canonical characterization `padicValInt_dvd_iff`,
while the exponent dictionary `ν_p n = (n.natAbs.factorization) p` is `Nat.factorization_def`. The
product reconstruction `n = ± ∏_p p ^ (ν_p n)` is `Nat.prod_pow_prime_padicValNat` together with the
sign factor `Int.sign`; the `Finsupp` form over the support is `Nat.prod_factorization_pow_eq_self`.

The three bridge theorems below tie the book's `ν_p` to `Nat.factorization` and reconstruct the
signed product; the labeled `#check` block records the canonical mathlib owners.
-/

public section

namespace Int

/-- Definition 1.3.1 (1): for a prime `p` and a non-zero integer `n`, the `p`-adic valuation `ν_p n`
(the exponent of `p` in the prime factorization of `n`) is the exponent of `p` in the factorization
of `n.natAbs`. This is the source's exponent dictionary, transported along `Int.natAbs`. -/
theorem padicValInt_eq_factorization {p : ℕ} (hp : p.Prime) {n : ℤ} (hn : n ≠ 0) :
    padicValInt p n = n.natAbs.factorization p := sorry

/-- Definition 1.3.1 (2): for a non-zero integer `n`, the positive part `n.natAbs` equals the finite
product `∏_p p ^ (ν_p n)` over the primes `p < m`, where `m` bounds `n.natAbs`. -/
theorem natAbs_eq_prod_pow_padicValInt {n : ℤ} (hn : n ≠ 0) {m : ℕ} (hm : n.natAbs < m) :
    n.natAbs = ∏ p ∈ Finset.range m with p.Prime, p ^ padicValInt p n := sorry

/-- Definition 1.3.1 (3): for a non-zero integer `n`, the signed prime factorization
`n = ± ∏_p p ^ (ν_p n)` holds, with the `±` exposed as the integer factor `n.sign`. -/
theorem eq_sign_mul_prod_pow_padicValInt {n : ℤ} (hn : n ≠ 0) {m : ℕ} (hm : n.natAbs < m) :
    n = n.sign * ∏ p ∈ Finset.range m with p.Prime, p ^ padicValInt p n := sorry

/-- If n = p^e*m and p does not divide m, the p-adic valuation is e. -/
theorem padicValInt_eq_exponent_of_not_dvd {p e : ℕ} (hp : p.Prime) (n m : ℤ)
    (he : n = (p : ℤ)^e * m) (hm : ¬ (p : ℤ) ∣ m) : padicValInt p n = e := by sorry

end Int

/-! Definition 1.3.1 — canonical mathlib owners reused (ν_p, its exponent dictionary, and the
product reconstruction over all primes). -/

#check padicValInt
#check padicValNat
#check Nat.factorization
#check Nat.factorization_def
#check Nat.prod_pow_prime_padicValNat
#check Nat.prod_factorization_pow_eq_self
#check padicValInt.of_nat
#check Int.sign_mul_natAbs
