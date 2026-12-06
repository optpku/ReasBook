/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Theorem 2.6.3 (source Theorem 2.11): Euler's phi function
# in terms of the prime factorization of `n`

The source states: if `n = p₁ ^ e₁ ⋯ pᵣ ^ eᵣ` is the factorization of `n` into primes, then

`φ(n) = ∏ i ∈ {1,…,r}, pᵢ ^ (eᵢ - 1) * (pᵢ - 1) = n * ∏ i ∈ {1,…,r}, (1 - 1 / pᵢ)`.

Two translations are used below.

First, the source's two displayed formulas are not both ring identities over one carrier: the left
one, `∏ pᵢ ^ (eᵢ - 1) * (pᵢ - 1)`, is a natural number, while the right one, `n * ∏ (1 - 1 / pᵢ)`,
involves the rational number `1 / pᵢ`. They are therefore recorded as the two atomic clauses
`Nat.totient_eq_prod_factorization`-style and `Nat.totient_eq_mul_prod_factors`-style statements,
related by the bridge `totient_eq_prod_factors_rat_bridge`. In mathlib the natural-number owner of
the left formula is `Nat.totient_eq_prod_factorization`, which instead indexes the product by the
`Finsupp` `n.factorization`; the equivalent `Finset`-indexed form proved here is the explicit
statement of the source's factorization `n = ∏ i ∈ t, pᵢ ^ eᵢ`, and the bridge
`totient_eq_prod_factorization_bridge` records the agreement of the two indexings.

Second, the source writes the factorization as the finite list `p₁ ^ e₁, …, pᵣ ^ eᵣ` of prime powers
with the primes `pᵢ` pairwise distinct. That data is carried here by a `Finset`-indexed family
`p : ι → ℕ` over an index type `ι` with the exponent function `e : ι → ℕ`, subject to the explicit
source hypotheses: `n ≠ 0`, each `p i` prime, each exponent `e i` positive (so every listed prime
genuinely occurs in `n`, equivalently `p i ∈ n.primeFactors`), the assigned prime powers multiply
back to `n`, and the prime powers are pairwise coprime (equivalently, the primes `p i` are pairwise
distinct). The
"pairwise relatively prime" setup of the source's Theorem 2.9 is reused through the `Set.Pairwise`
convention already used by `Nat.chineseRemainderOfFinset`.

This item is the totient formula; the multiplicativity Theorem 2.9 and the prime-power computation
Theorem 2.10 on which it rests belong to their own items and are cited here only as
`#check`-canonical owners.
-/

public section

universe u

/-- Theorem 2.6.3 (1): if `n = ∏ i ∈ t, p i ^ e i` is the factorization of `n ≠ 0` into primes —
`p i` prime, the primes `p i` pairwise distinct over `t` (hence the prime powers `p i ^ e i`
pairwise coprime over `t`), and every listed prime `p i` occurring in `n` with positive exponent
(`0 < e i`, equivalently `p i ∈ n.primeFactors`, which rules out the phantom `e i = 0` index) —
then Euler's phi function at `n` is the product `∏ i ∈ t, p i ^ (e i - 1) * (p i - 1)` of the
source's formula `pᵢ ^ (eᵢ - 1) * (pᵢ - 1)`. The pairwise-coprime hypothesis
`Nat.Coprime (p i) (p j)` is part of the source's "factorization into primes": without it the
displayed product double-counts a repeated prime and the identity fails. The canonical
natural-number owner is `Nat.totient_eq_prod_factorization`, which indexes the same product by
`n.factorization`. -/
theorem totient_eq_prod_primePowers {ι : Type u} {p : ι → ℕ} {e : ι → ℕ} {t : Finset ι}
    {n : ℕ} (hn : n ≠ 0) (hp : ∀ i ∈ t, (p i).Prime)
    (hcop : (t : Set ι).Pairwise fun i j ↦ Nat.Coprime (p i) (p j))
    (he : ∀ i ∈ t, 0 < e i)
    (hfac : n = ∏ i ∈ t, p i ^ e i) :
    n.totient = ∏ i ∈ t, p i ^ (e i - 1) * (p i - 1) := by
  rw [hfac]
  clear hfac hn n
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hiP := hp i (Finset.mem_insert_self i t)
    have hiE := he i (Finset.mem_insert_self i t)
    have hiC : Nat.Coprime (p i ^ e i) (∏ j ∈ t, p j ^ e j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      exact (hcop (Finset.mem_insert_self i t) (Finset.mem_insert_of_mem hj)
        (fun h ↦ hi (h ▸ hj))).pow _ _
    rw [Nat.totient_mul hiC, Nat.totient_prime_pow hiP hiE]
    congr 1
    exact ih (fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))
      (hcop.mono (fun j hj ↦ Finset.mem_insert_of_mem hj))
      (fun j hj ↦ he j (Finset.mem_insert_of_mem hj))

/-- Theorem 2.6.3 (2): under the same factorization hypotheses as clause (1) — `n ≠ 0`, `p i` prime
and pairwise distinct (equivalently `Nat.Coprime (p i) (p j)`) over `t`, each listed prime `p i`
occurring in `n` with positive exponent (`0 < e i`, equivalently `p i ∈ n.primeFactors`), and
`n = ∏ i ∈ t, p i ^ e i` — Euler's phi function at `n` equals `n * ∏ i ∈ t, (1 - 1 / p i)`, the
source's second formula. This is the rational form of the product formula, and its canonical owner
is `Nat.totient_eq_mul_prod_factors`. -/
theorem totient_eq_mul_prod_one_sub_inv {ι : Type u} {p : ι → ℕ} {e : ι → ℕ} {t : Finset ι}
    {n : ℕ} (hn : n ≠ 0) (hp : ∀ i ∈ t, (p i).Prime)
    (hcop : (t : Set ι).Pairwise fun i j ↦ Nat.Coprime (p i) (p j))
    (he : ∀ i ∈ t, 0 < e i)
    (hfac : n = ∏ i ∈ t, p i ^ e i) :
    (n.totient : ℚ) = n * ∏ i ∈ t, (1 - ((p i : ℚ))⁻¹) := by
  have hnat := totient_eq_prod_primePowers hn hp hcop he hfac
  rw [hnat, Nat.cast_prod, hfac, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hp0 : (p i : ℚ) ≠ 0 := by exact_mod_cast (hp i hi).ne_zero
  have hex : e i = e i - 1 + 1 := by have := he i hi; omega
  rw [Nat.cast_mul, Nat.cast_sub (hp i hi).one_le, Nat.cast_one, Nat.cast_pow, Nat.cast_pow]
  conv_rhs => rw [hex, pow_succ]
  field_simp <;> ring

/-- Bridge between the source's two formulas: the natural-number product
`∏ i ∈ t, p i ^ (e i - 1) * (p i - 1)` and the rational expression `n * ∏ i ∈ t, (1 - 1 / p i)`
agree after the canonical coercion `ℕ → ℚ`, so the two clauses of Theorem 2.6.3 are the same
number- and rational-valued readings of one product formula, under the same pairwise distinct
primes `p i` over `t`, each occurring in `n` with positive exponent (`0 < e i`, equivalently
`p i ∈ n.primeFactors`). -/
theorem totient_eq_prod_factors_rat_bridge {ι : Type u} {p : ι → ℕ} {e : ι → ℕ} {t : Finset ι}
    {n : ℕ} (hn : n ≠ 0) (hp : ∀ i ∈ t, (p i).Prime)
    (hcop : (t : Set ι).Pairwise fun i j ↦ Nat.Coprime (p i) (p j))
    (he : ∀ i ∈ t, 0 < e i)
    (hfac : n = ∏ i ∈ t, p i ^ e i) :
    ((∏ i ∈ t, p i ^ (e i - 1) * (p i - 1) : ℕ) : ℚ) = n * ∏ i ∈ t, (1 - ((p i : ℚ))⁻¹) := by
  rw [← totient_eq_prod_primePowers hn hp hcop he hfac]
  exact totient_eq_mul_prod_one_sub_inv hn hp hcop he hfac

/-- Bridge between the `Finset`-indexed presentation of Theorem 2.6.3 and the canonical
`Finsupp.factorization`-indexed owner `Nat.totient_eq_prod_factorization`: for `n ≠ 0` and any
`Finset`-indexed factorization `n = ∏ i ∈ t, p i ^ e i` into prime powers with the primes `p i`
pairwise distinct (equivalently `Nat.Coprime (p i) (p j)`) and each occurring in `n` with positive
exponent (`0 < e i`, equivalently `p i ∈ n.primeFactors`) over `t`, the two products agree, so
clause (1) and `Nat.totient_eq_prod_factorization` are the same statement. -/
theorem totient_eq_prod_factorization_bridge {ι : Type u} {p : ι → ℕ} {e : ι → ℕ}
    {t : Finset ι} {n : ℕ} (hn : n ≠ 0) (hp : ∀ i ∈ t, (p i).Prime)
    (hcop : (t : Set ι).Pairwise fun i j ↦ Nat.Coprime (p i) (p j))
    (he : ∀ i ∈ t, 0 < e i)
    (hfac : n = ∏ i ∈ t, p i ^ e i) :
    (∏ i ∈ t, p i ^ (e i - 1) * (p i - 1))
      = n.factorization.prod fun q k ↦ q ^ (k - 1) * (q - 1) := by
  rw [← totient_eq_prod_primePowers hn hp hcop he hfac]
  exact Nat.totient_eq_prod_factorization hn

-- Canonical mathlib owners of Theorem 2.6.3 and of the two theorems on which the source's
-- derivation rests (Theorem 2.9, Theorem 2.10).
#check Nat.totient_eq_prod_factorization
#check Nat.totient_eq_mul_prod_factors
#check Nat.totient_eq_div_primeFactors_mul
#check Nat.totient_mul_prod_primeFactors
#check Nat.totient_prime_pow
#check Nat.totient_prime
#check Nat.totient_mul
#check Nat.totient_one

-- The source's factorization data `n = ∏ i, pᵢ ^ eᵢ` and its "pairwise relatively prime"
-- hypotheses, as they appear in the statements above.
#check Nat.prime_of_mem_primeFactors
#check Nat.prod_primeFactors_pow_factorization
#check Nat.pairwise_coprime_pow_primeFactors_factorization
#check Nat.Coprime.prod_left
#check Nat.Coprime.prod_right
#check Set.Pairwise

-- The theorem at the source's own examples: `φ(1) = 1`, `φ(2) = 1`, `φ(3) = 2`, `φ(4) = 2`, and
-- `φ(p ^ e) = p ^ (e - 1) * (p - 1)`.
#check Nat.totient_one
#check Nat.totient_two
#check (Nat.totient_prime_pow Nat.prime_three (show 0 < 3 by norm_num))

end
