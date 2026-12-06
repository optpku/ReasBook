/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_1_3_Carmichael
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Theorem 10.1.2 (source §10.2): structure of the prime factorization of a Carmichael number

Reusable arithmetic consequences of `Ch10.IsCarmichael n`, consumed by the chapter's later
factorization of Carmichael numbers (Algorithm 10.4). Each conclusion is stated for an arbitrary
prime divisor `p ∣ n` of `n` rather than for a chosen enumeration of the distinct prime divisors:

* `prime_divisor_dvd_sub_one` : `p - 1 ∣ n - 1`, the source's `(pᵢ - 1) ∣ (n - 1)`;
* `prime_factorization_eq_one` : `n.factorization p = 1`, i.e. the prime factors occur to
  multiplicity one (the source's "distinct primes");
* `three_le_primeFactors_card` : `n` has at least three distinct prime factors (`r ≥ 3`).

The source-facing conjunction carrying the verbatim label lives in `Ch10/Theorem_10_1_2.lean`.
Statements only; deferred proof bodies are exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

namespace IsCarmichael

/-- A Carmichael number is nonzero: the predicate contains `1 < n`. -/
theorem isCarmichael_ne_zero {n : ℕ} (h : IsCarmichael n) : n ≠ 0 :=
  by
    have hh := (isCarmichael_not_prime n h).2
    omega

/-- The source's clause `(pᵢ - 1) ∣ (n - 1)`, for an arbitrary prime divisor `p` of a Carmichael
number `n`: `p - 1` divides `n - 1`. -/
theorem prime_divisor_dvd_sub_one {n p : ℕ} (h : IsCarmichael n) (hp : p.Prime) (hpn : p ∣ n) :
    p - 1 ∣ n - 1 :=
  by
    have hpow (u : (ZMod n)ˣ) : u ^ (n - 1) = 1 := by
      apply Units.ext
      have hm : (u : ZMod n) ∈ fermatSet n := by
        rw [isCarmichael_fermatSet_eq n h]
        exact ⟨u, rfl⟩
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using ((mem_fermatSet n _).mp hm).2
    have hred {a : ℕ} (hd : a ∣ n) (v : (ZMod a)ˣ) : v ^ (n - 1) = 1 := by
      letI : NeZero n := ⟨h.isCarmichael_ne_zero⟩
      obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd v
      rw [← hu, ← map_pow, hpow, map_one]
    letI : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
    have hd := orderOf_dvd_of_pow_eq_one (hred hpn u)
    rw [hu, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hd
    exact hd

/-- Distinctness of the prime factors of a Carmichael number, in prime-factorization form: every
prime divisor `p` of a Carmichael number `n` occurs to multiplicity exactly one,
`n.factorization p = 1`. -/
theorem prime_factorization_eq_one {n p : ℕ} (h : IsCarmichael n) (hp : p.Prime) (hpn : p ∣ n) :
    n.factorization p = 1 :=
  by
    have hpow (u : (ZMod n)ˣ) : u ^ (n - 1) = 1 := by
      apply Units.ext
      have hm : (u : ZMod n) ∈ fermatSet n := by
        rw [isCarmichael_fermatSet_eq n h]
        exact ⟨u, rfl⟩
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using ((mem_fermatSet n _).mp hm).2
    have hred {a : ℕ} (hd : a ∣ n) (v : (ZMod a)ˣ) : v ^ (n - 1) = 1 := by
      letI : NeZero n := ⟨h.isCarmichael_ne_zero⟩
      obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd v
      rw [← hu, ← map_pow, hpow, map_one]
    have hpos := hp.factorization_pos_of_dvd h.isCarmichael_ne_zero hpn
    by_contra hh
    have hpp : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization h.isCarmichael_ne_zero).mpr (by omega)
    let A := ZMod (p ^ 2)
    let z : A := p
    have hz : z ^ 2 = 0 := by
      change (p : ZMod (p ^ 2)) ^ 2 = 0
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self _
    have ht : (1 + z) * (1 - z) = 1 := by
      calc
        (1 + z) * (1 - z) = 1 - z ^ 2 := by ring
        _ = 1 := by simp [hz]
    let u : Aˣ := ⟨1 + z, 1 - z, ht, by rw [mul_comm, ht]⟩
    have ha : ∀ k : ℕ, (1 + z) ^ k = 1 + (k : A) * z := by
      intro k
      induction k with
      | zero => simp
      | succ k hk =>
        rw [pow_succ, hk, Nat.cast_succ]
        calc
          (1 + (k : A) * z) * (1 + z) = (1 + ((k : A) + 1) * z) + (k : A) * z ^ 2 := by ring
          _ = _ := by simp [hz]
    have hv := congrArg (fun x : Aˣ => (x : A)) (hred hpp u)
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hv
    change (1 + z) ^ (n - 1) = 1 at hv
    rw [ha, add_eq_left] at hv
    change ((n - 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 at hv
    rw [← Nat.cast_mul] at hv
    have hpp' := (ZMod.natCast_eq_zero_iff _ _).mp hv
    rw [pow_two] at hpp'
    have hb := Nat.dvd_of_mul_dvd_mul_right hp.pos hpp'
    have hn := (isCarmichael_not_prime n h).2
    have h1 : p ∣ 1 := by
      apply (Nat.dvd_add_iff_right hb).mpr
      rwa [Nat.sub_add_cancel (by omega)]
    exact hp.not_dvd_one h1

/-- The source's lower bound `r ≥ 3` on the number `r` of distinct prime factors: a Carmichael
number has at least three distinct prime factors. -/
theorem three_le_primeFactors_card (n : ℕ) (h : IsCarmichael n) : 3 ≤ n.primeFactors.card :=
  by
    have hprod : n = ∏ p ∈ n.primeFactors, p := by
      calc
        n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Nat.prod_primeFactors_pow_factorization h.isCarmichael_ne_zero
        _ = _ := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [h.prime_factorization_eq_one (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), pow_one]
    have hn := isCarmichael_not_prime n h
    have hsmall (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a < b) (heq : n = a * b) : False := by
      have hdvd : b ∣ n := heq.symm ▸ dvd_mul_left b a
      have hd := h.prime_divisor_dvd_sub_one hb hdvd
      have hab' : a ≤ a * b := Nat.le_mul_of_pos_right a hb.pos
      have ha2 := ha.two_le
      have hb2 := hb.two_le
      have hsplit : a * b - 1 = a * (b - 1) + (a - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      rw [heq, hsplit] at hd
      have hd' : b - 1 ∣ a - 1 := (Nat.dvd_add_iff_right (dvd_mul_left _ _)).mpr hd
      have hle : b - 1 ≤ a - 1 := Nat.le_of_dvd (by omega) hd'
      omega
    by_contra hh
    rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 by omega) with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      have hm : p ∈ n.primeFactors := by rw [hp] <;> simp
      have hprime := Nat.prime_of_mem_primeFactors hm
      rw [hp, Finset.prod_singleton] at hprod
      exact hn.1 (hprod.symm ▸ hprime)
    · obtain ⟨p, q, hne, hpq⟩ := Finset.card_eq_two.mp h2
      have hmp : p ∈ n.primeFactors := by rw [hpq] <;> simp
      have hmq : q ∈ n.primeFactors := by rw [hpq] <;> simp
      rw [hpq, Finset.prod_pair hne] at hprod
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hsmall p q (Nat.prime_of_mem_primeFactors hmp) (Nat.prime_of_mem_primeFactors hmq) hlt hprod
      · exact hsmall q p (Nat.prime_of_mem_primeFactors hmq) (Nat.prime_of_mem_primeFactors hmp) hlt
          (hprod.trans (mul_comm _ _))

/-- A Carmichael number is the product of its distinct prime divisors,
`n = ∏ p ∈ n.primeFactors, p`; combined with squarefreeness this recovers the source form
`n = p₁ ⋯ pᵣ` for the distinct prime divisors. -/
theorem eq_prod_primeFactors (n : ℕ) (h : IsCarmichael n) :
    n = ∏ p ∈ n.primeFactors, p :=
  by
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization h.isCarmichael_ne_zero
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [h.prime_factorization_eq_one (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), pow_one]

end IsCarmichael

end Ch10
