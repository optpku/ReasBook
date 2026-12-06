/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Factors
public import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Prime.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Proposition_1_1_1

public section

namespace Nat

/-- Assumption 1.1.2: every positive integer `n` is a product of a (possibly empty) list of primes,
`∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = n`. The empty list handles `n = 1` (the product of zero
primes) and `[n]` handles a prime `n` (the product of one prime); the witness in mathlib is the
canonical prime-factor list `Nat.primeFactorsList n`. -/
theorem exists_prime_list_prod_eq (n : ℕ) (hn : 0 < n) :
    ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = n := by
  refine ⟨n.primeFactorsList, ?_, Nat.prod_primeFactorsList hn.ne'⟩
  intro p hp
  exact Nat.prime_of_mem_primeFactorsList hp

/-- The canonical mathlib witness for Assumption 1.1.2: every member of `Nat.primeFactorsList n` is
prime and the list has product `n` for `n ≠ 0`. -/
theorem primeFactorsList_prod_and_prime (n : ℕ) (hn : 0 < n) :
    (∀ p ∈ Nat.primeFactorsList n, p.Prime) ∧ (Nat.primeFactorsList n).prod = n := by
  exact ⟨fun _ hp ↦ Nat.prime_of_mem_primeFactorsList hp, Nat.prod_primeFactorsList hn.ne'⟩

/-- Source base case of Assumption 1.1.2: `1` is the product of zero primes, witnessed by the empty
list, whose product is the empty product `1`. -/
theorem exists_prime_list_prod_eq_one : ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = 1 := by
  exact ⟨[], by simp⟩

/-- Source prime case of Assumption 1.1.2: a prime `p` is the product of one prime, witnessed by the
singleton list `[p]`. -/
theorem exists_prime_list_prod_eq_prime {p : ℕ} (hp : p.Prime) :
    ∃ l : List ℕ, (∀ q ∈ l, q.Prime) ∧ l.prod = p := by
  exact ⟨[p], by simpa using hp⟩

/-- Source concatenation step of Assumption 1.1.2: the product of prime lists for `a` and for `b`
gives a product of primes equal to `a * b`, by list concatenation. -/
theorem exists_prime_list_prod_eq_mul {a b : ℕ}
    (ha : ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = a)
    (hb : ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = b) :
    ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = a * b := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  refine ⟨u ++ v, ?_, List.prod_append⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hu p hp
  · exact hv p hp

/-- Source composite case of Assumption 1.1.2: for composite `n` and a nontrivial factorization
`n = a * b` with `1 < a < n` and `1 < b < n`, factorizations of `a` and of `b` produce a
factorization of `n` (the induction hypothesis is used on `a` and on `b`). -/
theorem exists_prime_list_prod_eq_of_composite_mul {n a b : ℕ} (hn : n.Composite)
    (ha : 1 < a) (ha' : a < n) (hb : 1 < b) (hb' : b < n) (hab : a * b = n)
    (haF : ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = a)
    (hbF : ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = b) :
    ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = n := by
  rw [← hab]
  exact exists_prime_list_prod_eq_mul haF hbF

/-- Strong-induction form of Assumption 1.1.2: if for every positive `m` a factorization of every
positive `k < m` produces a factorization of `m`, then every positive `n` has a prime-product
factorization. This records the source's induction scheme at the statement level. -/
theorem exists_prime_list_prod_eq_of_strong_induction
    (h : ∀ m : ℕ, 0 < m →
      (∀ k : ℕ, 0 < k → k < m → ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = k) →
      ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = m) :
    ∀ n : ℕ, 0 < n → ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.prod = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih => exact fun hn ↦ h n hn fun k hk hkn ↦ ih k hkn hk

end Nat

namespace Int

/-- An integer `n` is a signed product of prime powers: there are a sign `σ = ±1`, a finite set `s`
of primes, and a positive exponent `e p` for each `p ∈ s`, with

`n = σ * ∏ p ∈ s, (p : ℤ) ^ e p`.

This is the "can be expressed as" (existence) assertion of Theorem 1.1.4 for the integer `n`. -/
def HasSignedPrimeFactorization (n : ℤ) : Prop :=
  ∃ (σ : ℤ) (s : Finset ℕ) (e : ℕ → ℕ),
    (σ = 1 ∨ σ = -1) ∧ (∀ p ∈ s, p.Prime) ∧ (∀ p ∈ s, 0 < e p) ∧
      n = σ * ∏ p ∈ s, (p : ℤ) ^ e p

/-- The uniqueness assertion of Theorem 1.1.4 for the integer `n`: any two signed prime-power
expressions of `n`, say `σ * ∏ p ∈ s, (p : ℤ) ^ e p = n` and `σ' * ∏ p ∈ s', (p : ℤ) ^ e' p = n`,
with signs `σ, σ' ∈ {1, -1}`, prime bases, and positive exponents, agree: the signs are equal and
the prime–exponent pairs agree as multisets, which is exactly "unique, up to a reordering of the
primes". -/
def UniqueSignedPrimeFactorization (n : ℤ) : Prop :=
  ∀ (σ σ' : ℤ) (s s' : Finset ℕ) (e e' : ℕ → ℕ),
    (σ = 1 ∨ σ = -1) → (σ' = 1 ∨ σ' = -1) →
      (∀ p ∈ s, p.Prime) → (∀ p ∈ s, 0 < e p) →
        (∀ p ∈ s', p.Prime) → (∀ p ∈ s', 0 < e' p) →
          σ * ∏ p ∈ s, (p : ℤ) ^ e p = n → σ' * ∏ p ∈ s', (p : ℤ) ^ e' p = n →
            (σ, s.val.map (fun p ↦ (p, e p))) = (σ', s'.val.map (fun p ↦ (p, e' p)))

/-- Multiplying by `-1` changes nothing but the sign: `-n` is a signed product of prime powers
exactly when `n` is, since both the sign `σ` and its negation `-σ` lie in `{1, -1}`. This is the
"multiply `n` by `-1`" step of Assumption 1.1.1. -/
theorem hasSignedPrimeFactorization_neg_iff (n : ℤ) :
    HasSignedPrimeFactorization (-n) ↔ HasSignedPrimeFactorization n := by
  have flip (m : ℤ) (hm : HasSignedPrimeFactorization m) : HasSignedPrimeFactorization (-m) := by
    obtain ⟨σ, s, e, hσ, hp, he, h⟩ := hm
    refine ⟨-σ, s, e, ?_, hp, he, ?_⟩
    · rcases hσ with rfl | rfl <;> simp
    · rw [h, neg_mul]
  exact ⟨fun h ↦ by simpa only [neg_neg] using flip (-n) h, fun h ↦ flip n h⟩

/-- Multiplying by `-1` changes nothing but the sign, so it also preserves uniqueness of the signed
prime-power expression: `UniqueSignedPrimeFactorization (-n) ↔ UniqueSignedPrimeFactorization n`.
This is the "multiply `n` by `-1`" step of Assumption 1.1.1 on the uniqueness side. -/
theorem uniqueSignedPrimeFactorization_neg_iff (n : ℤ) :
    UniqueSignedPrimeFactorization (-n) ↔ UniqueSignedPrimeFactorization n := by
  have flip (m : ℤ) (hm : UniqueSignedPrimeFactorization m) :
      UniqueSignedPrimeFactorization (-m) := by
    intro σ σ' s s' e e' hσ hσ' hp he hp' he' h h'
    have negSign {t : ℤ} (ht : t = 1 ∨ t = -1) : -t = 1 ∨ -t = -1 := by
      rcases ht with rfl | rfl <;> simp
    have hm₁ : (-σ) * ∏ p ∈ s, (p : ℤ) ^ e p = m := by
      rw [neg_mul, h, neg_neg]
    have hm₂ : (-σ') * ∏ p ∈ s', (p : ℤ) ^ e' p = m := by
      rw [neg_mul, h', neg_neg]
    have pairs := hm (-σ) (-σ') s s' e e' (negSign hσ) (negSign hσ') hp he hp' he' hm₁ hm₂
    obtain ⟨signs, factors⟩ := Prod.mk.inj pairs
    exact Prod.ext (neg_injective signs) factors
  exact ⟨fun h ↦ by simpa only [neg_neg] using flip (-n) h, fun h ↦ flip n h⟩

/-- Assumption 1.1.1 (1): to prove the existence part of Theorem 1.1.4 it suffices to treat the case
of a positive integer, since otherwise one multiplies `n` by `-1` and reduces to that case.
Concretely, if every positive integer is a signed product of prime powers, then so is every non-zero
integer `n`: the positive integer `|n|` is such a product, and `n = n.sign * |n|` changes only the
sign. -/
theorem hasSignedPrimeFactorization_of_pos
    (h : ∀ m : ℤ, 0 < m → HasSignedPrimeFactorization m) :
    ∀ n : ℤ, n ≠ 0 → HasSignedPrimeFactorization n := by
  intro n hn
  by_cases hp : 0 < n
  · exact h n hp
  · exact (hasSignedPrimeFactorization_neg_iff n).mp (h (-n) (by omega))

/-- Assumption 1.1.1 (2): to prove the uniqueness part of Theorem 1.1.4 it suffices to treat the
case of a positive integer. Concretely, if the signed prime-power expression of every positive
integer is unique up to reordering, then the same holds for every non-zero integer `n`: the sign
decomposition `n = n.sign * |n|` shows that two expressions for `n` give two expressions for the
positive integer `|n|`, whose primes and exponents must then coincide. -/
theorem uniqueSignedPrimeFactorization_of_pos
    (h : ∀ m : ℤ, 0 < m → UniqueSignedPrimeFactorization m) :
    ∀ n : ℤ, n ≠ 0 → UniqueSignedPrimeFactorization n := by
  intro n hn
  by_cases hp : 0 < n
  · exact h n hp
  · exact (uniqueSignedPrimeFactorization_neg_iff n).mp (h (-n) (by omega))

end Int

namespace Int

/-- The finite set of prime bases occurring in the canonical factorization of a non-zero integer
`n`, namely the prime factors of `n.natAbs`, which coincide with the support of
`n.natAbs.factorization` by `Nat.support_factorization`. -/
def signedPrimeFactors (n : ℤ) : Finset ℕ := n.natAbs.primeFactors

/-- The multiset of prime–exponent pairs cut out by a finite set `s` of bases and an exponent
function `e` on `ℕ`. Recording pairs in a multiset makes "unique up to a reordering" literal
multiset equality. -/
def primePowerPairs (s : Finset ℕ) (e : ℕ → ℕ) : Multiset (ℕ × ℕ) :=
  s.val.map (fun p ↦ (p, e p))

/-- The canonical multiset of prime–exponent pairs of a non-zero integer `n`: the pairs
`(p, n.natAbs.factorization p)` over the support of `n.natAbs.factorization`. -/
abbrev canonicalPrimePowerPairs (n : ℤ) : Multiset (ℕ × ℕ) :=
  primePowerPairs (signedPrimeFactors n) n.natAbs.factorization

/-- The signed product of prime powers of a non-zero integer `n`,
`n.sign * ∏ p ∈ signedPrimeFactors n, (p : ℤ) ^ n.natAbs.factorization p`, as an element of `ℤ`
(reducing the integral base `p : ℤ` to a natural power). -/
abbrev signedPrimePowerProd (n : ℤ) : ℤ :=
  n.sign * ∏ p ∈ signedPrimeFactors n, (p : ℤ) ^ n.natAbs.factorization p

/-- Theorem 1.1.4 (1) (existence part of the fundamental theorem of arithmetic): every non-zero
integer `n` is a signed product of prime powers,

`n = n.sign * ∏ p ∈ (Nat.factorization n.natAbs).support, (p : ℤ) ^ Nat.factorization n.natAbs p`.

The primes `p₁, …, pᵣ` are the members of the finite set `(Nat.factorization n.natAbs).support`,
so they are pairwise distinct, and each occurs with the positive exponent
`Nat.factorization n.natAbs p`. -/
theorem eq_sign_mul_prod_factorization_support (n : ℤ) (hn : n ≠ 0) :
    n = n.sign * ∏ p ∈ (Nat.factorization n.natAbs).support,
      (p : ℤ) ^ Nat.factorization n.natAbs p := by
  have h := congrArg (fun x : ℕ ↦ (x : ℤ))
    (Nat.prod_factorization_pow_eq_self (n := n.natAbs) (by simpa using hn))
  simp only [Finsupp.prod, Nat.cast_prod, Nat.cast_pow] at h
  rw [h, Int.sign_mul_natAbs]

/-- Theorem 1.1.4 (2) (uniqueness part of the fundamental theorem of arithmetic): a signed
prime-power expression of a non-zero integer is unique up to a reordering of the primes.
Precisely, if `n = σ * ∏ p ∈ s, (p : ℤ) ^ e p = σ' * ∏ p ∈ s', (p : ℤ) ^ e' p`, where the signs
`σ, σ'` are each `±1`, the bases are finite sets of primes, and the exponents are positive on those
sets, then the signs agree and the prime-power pairs agree as multisets, which records exactly
"unique, up to a reordering of the primes". -/
theorem eq_of_sign_mul_prod_prime_powers {σ σ' : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hσ' : σ' = 1 ∨ σ' = -1) {s s' : Finset ℕ} {e e' : ℕ → ℕ} (hsp : ∀ p ∈ s, p.Prime)
    (hse : ∀ p ∈ s, 0 < e p) (hsp' : ∀ p ∈ s', p.Prime) (hse' : ∀ p ∈ s', 0 < e' p)
    (h : σ * ∏ p ∈ s, (p : ℤ) ^ e p = σ' * ∏ p ∈ s', (p : ℤ) ^ e' p) :
    (σ, s.val.map (fun p ↦ (p, e p))) = (σ', s'.val.map (fun p ↦ (p, e' p))) := by
  have castProd (t : Finset ℕ) (d : ℕ → ℕ) :
      (∏ p ∈ t, (p : ℤ) ^ d p) = ((∏ p ∈ t, p ^ d p : ℕ) : ℤ) := by
    simp only [Nat.cast_prod, Nat.cast_pow]
  have hsAbs : σ.natAbs = 1 := by rcases hσ with rfl | rfl <;> decide
  have hsAbs' : σ'.natAbs = 1 := by rcases hσ' with rfl | rfl <;> decide
  have habs := congrArg Int.natAbs h
  rw [castProd, castProd, Int.natAbs_mul, Int.natAbs_mul, hsAbs, hsAbs',
    Int.natAbs_natCast, Int.natAbs_natCast, one_mul, one_mul] at habs
  have hsameProd : (∏ p ∈ s, (p : ℤ) ^ e p) = ∏ p ∈ s', (p : ℤ) ^ e' p := by
    simp only [castProd, habs]
  have hProdNeZero : (∏ p ∈ s', (p : ℤ) ^ e' p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr
      (fun p hp ↦ pow_ne_zero _ (by exact_mod_cast (hsp' p hp).ne_zero))
  have hsameSign : σ = σ' :=
    mul_right_cancel₀ hProdNeZero (hsameProd ▸ h)
  have factor_exp (t : Finset ℕ) (d : ℕ → ℕ) (ht : ∀ p ∈ t, p.Prime) (q : ℕ) :
      (∏ p ∈ t, p ^ d p).factorization q = if q ∈ t then d q else 0 := by
    classical
    rw [Nat.factorization_prod_apply (fun p hp ↦ pow_ne_zero _ (ht p hp).ne_zero)]
    calc
      _ = ∑ p ∈ t, if p = q then d p else 0 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(ht p hp).factorization_pow, Finsupp.single_apply]
      _ = _ := by simp
  have hpred (q : ℕ) : (if q ∈ s then e q else 0) = if q ∈ s' then e' q else 0 := by
    rw [← factor_exp s e hsp, ← factor_exp s' e' hsp', habs]
  have hSameSet : s = s' := by
    ext q
    constructor
    · intro hq
      by_contra hq'
      have hq0 := hse q hq
      simpa [hq, hq', hq0.ne'] using hpred q
    · intro hq'
      by_contra hq
      have hq0 := hse' q hq'
      simpa [hq, hq', hq0.ne', Ne.symm hq0.ne'] using hpred q
  subst s'
  have hpair : s.val.map (fun p ↦ (p, e p)) = s.val.map (fun p ↦ (p, e' p)) := by
    apply Multiset.map_congr rfl
    intro q hq
    have hq' : q ∈ s := hq
    simpa [hq'] using hpred q
  rw [hsameSign, hpair]

/-- Proposition 1.1.2 (1): every non-zero integer is the signed product of its prime powers,
`n = n.sign * ∏ p ∈ n.natAbs.primeFactors, (p : ℤ) ^ n.natAbs.factorization p`, the product
being `Int.signedPrimePowerProd n`. The
primes are the members of the finite support of `n.natAbs.factorization`, so they are pairwise
distinct, and each occurs with the positive exponent `n.natAbs.factorization p`; for `n = ±1`
the support is empty and the product is `1`, matching the source's convention `r = 0`. -/
theorem signedPrimeFactorization_eq (n : ℤ) (hn : n ≠ 0) :
    n = signedPrimePowerProd n := by
  simpa only [signedPrimePowerProd, signedPrimeFactors, Nat.support_factorization] using
    eq_sign_mul_prod_factorization_support n hn

/-- For a non-zero integer `n`, every member of `Int.signedPrimeFactors n` is prime. -/
theorem signedPrimeFactors_prime (n : ℤ) (hn : n ≠ 0) :
    ∀ p ∈ signedPrimeFactors n, p.Prime := by
  intro p hp
  exact Nat.prime_of_mem_primeFactors hp

/-- For a non-zero integer `n`, the bases in `Int.signedPrimeFactors n` carry positive exponents
`n.natAbs.factorization p`, matching the source's "positive integers" `eᵢ`. -/
theorem signedPrimeFactors_pos (n : ℤ) (hn : n ≠ 0) :
    ∀ p ∈ signedPrimeFactors n, 0 < n.natAbs.factorization p := by
  intro p hp
  change p ∈ n.natAbs.primeFactors at hp
  rw [← Nat.support_factorization] at hp
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

/-- Proposition 1.1.2 (2): the signed prime-power expression of a non-zero integer is unique up to
a reordering of the primes. Precisely, if a non-zero integer `n` is written as a signed product
`n = n.sign * ∏ p ∈ s, (p : ℤ) ^ e p` over a finite set `s` of distinct primes (the finset
carries distinctness) with positive exponents on `s`, then the multiset of prime-power pairs
`(p, e p)` agrees with the canonical multiset of pairs `(p, n.natAbs.factorization p)` over the
support of `n.natAbs.factorization`; the empty case `s = ∅` is `n = ±1`. Recorded as a multiset,
this is exactly "unique up to a reordering of the primes". -/
theorem signedPrimeFactorization_unique (n : ℤ) (hn : n ≠ 0)
    {s : Finset ℕ} {e : ℕ → ℕ} (hsp : ∀ p ∈ s, p.Prime) (hse : ∀ p ∈ s, 0 < e p)
    (h : n = n.sign * ∏ p ∈ s, (p : ℤ) ^ e p) :
    primePowerPairs s e = canonicalPrimePowerPairs n := by
  have hsign : n.sign = 1 ∨ n.sign = -1 := by
    by_cases hp : 0 < n
    · exact Or.inl (Int.sign_eq_one_iff_pos.mpr hp)
    · exact Or.inr (Int.sign_eq_neg_one_iff_neg.mpr (by omega))
  have canonical := signedPrimeFactorization_eq n hn
  have paired := eq_of_sign_mul_prod_prime_powers hsign hsign hsp hse
    (signedPrimeFactors_prime n hn) (signedPrimeFactors_pos n hn) (h.symm.trans canonical)
  exact congrArg Prod.snd paired

/-- Companion form of signed prime-power uniqueness: two signed prime-power expressions of the
same non-zero integer `n` agree after normalizing to the canonical multiset of
`n.natAbs.factorization` (see `Int.signedPrimeFactorization_unique`). -/
theorem signedPrimeFactorization_unique_pair (n : ℤ) (hn : n ≠ 0)
    {s s' : Finset ℕ} {e e' : ℕ → ℕ} (hsp : ∀ p ∈ s, p.Prime) (hse : ∀ p ∈ s, 0 < e p)
    (hsp' : ∀ p ∈ s', p.Prime) (hse' : ∀ p ∈ s', 0 < e' p)
    (h : n = n.sign * ∏ p ∈ s, (p : ℤ) ^ e p)
    (h' : n = n.sign * ∏ p ∈ s', (p : ℤ) ^ e' p) :
    primePowerPairs s e = primePowerPairs s' e' := by
  exact (signedPrimeFactorization_unique n hn hsp hse h).trans
    (signedPrimeFactorization_unique n hn hsp' hse' h').symm

end Int

namespace Int

/-- Theorem 1.1.4 (3): the source's note that for `n = ±1` the expression of Theorem 1.1.4 has
`r = 0`, the product of zero terms being `1`; in the canonical framework this says that
`(Nat.factorization n.natAbs).support` is empty exactly when `n = ±1`. -/
theorem natAbs_factorization_support_eq_empty_iff {n : ℤ} (hn : n ≠ 0) :
    (Nat.factorization n.natAbs).support = ∅ ↔ n = 1 ∨ n = -1 := by
  rw [Finsupp.support_eq_empty, Nat.factorization_eq_zero_iff']
  have hn' : n.natAbs ≠ 0 := by simpa using hn
  rw [or_iff_right hn']
  omega

end Int

end
