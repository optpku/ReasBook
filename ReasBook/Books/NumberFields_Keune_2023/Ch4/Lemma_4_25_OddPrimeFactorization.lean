/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Notation_4_18
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

noncomputable section

namespace Int

structure OddPrimeFactorization (n : ℤ) where
  /-- The sign part `u` of the factorization, an element of `ℤˣ`; the unit `u = sign * 2 ^ twoPow`
  lies in `{±2 ^ k | k : ℕ}` (`unit_val_eq_or`). -/
  sign : ℤˣ
  /-- The exponent of the power of `2` in the unit part `u = sign * 2 ^ twoPow`. -/
  twoPow : ℕ
  /-- The exponents of the odd twisted primes; its support is the finite set of odd primes
  occurring in the factorization, with positive exponents. -/
  exponents : ℕ →₀ ℕ
  /-- Each element of the support of `exponents` is a prime; together with
  `ne_two_of_mem_support` this says that the factors are odd primes. -/
  prime_of_mem_support : ∀ p ∈ exponents.support, p.Prime
  /-- No element of the support of `exponents` is `2`, so the twisted primes are odd. -/
  ne_two_of_mem_support : ∀ p ∈ exponents.support, p ≠ 2

  factorization_eq : n = (sign : ℤ) * 2 ^ twoPow * exponents.prod (fun p k => oddTwist (p : ℤ) ^ k)

namespace OddPrimeFactorization

private theorem twisted_prod_natAbs (f : ℕ →₀ ℕ) :
    (f.prod fun p k => oddTwist (p : ℤ)^k).natAbs = f.prod (· ^ ·) := by
  change natAbsHom (f.prod _) = _
  rw [map_finsuppProd]
  apply Finsupp.prod_congr
  intro p hp
  simp [natAbsHom_apply, natAbs_pow, oddTwist_natAbs]

private theorem all_exponents {n : ℤ} (F : OddPrimeFactorization n) :
    n.natAbs.factorization = Finsupp.single 2 F.twoPow + F.exponents := by
  have h := congrArg natAbs F.factorization_eq
  simp only [natAbs_mul, natAbs_pow, natAbs_of_isUnit F.sign.isUnit, one_mul,
    twisted_prod_natAbs] at h
  change n.natAbs = 2 ^ F.twoPow * F.exponents.prod (· ^ ·) at h
  rw [h, Nat.factorization_mul (pow_ne_zero _ (by decide : 2 ≠ 0)) _,
    Nat.prime_two.factorization_pow, Nat.prod_pow_factorization_eq_self F.prime_of_mem_support]
  exact Finsupp.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (F.prime_of_mem_support p hp).ne_zero)

private theorem exponents_two {n : ℤ} (F : OddPrimeFactorization n) : F.exponents 2 = 0 := by
  by_contra h
  exact F.ne_two_of_mem_support 2 (Finsupp.mem_support_iff.mpr h) rfl

/-- The exponent of `2` of a factorization of `n` is the value at `2` of mathlib's canonical
exponent function `n.natAbs.factorization`. -/
theorem twoPow_eq {n : ℤ} (F : OddPrimeFactorization n) :
    F.twoPow = (n.natAbs).factorization 2 := by
  rw [all_exponents F]
  simp [exponents_two]

/-- The odd-prime exponents of a factorization of `n` are mathlib's canonical exponent function
`n.natAbs.factorization` away from `2`. -/
theorem exponents_eq {n : ℤ} (F : OddPrimeFactorization n) :
    F.exponents = (n.natAbs).factorization.filter (fun p => p ≠ 2) := by
  ext p
  by_cases h : p = 2
  · subst p
    simp [exponents_two]
  · simp [h, all_exponents F]

theorem odd_of_mem_support {n : ℤ} (F : OddPrimeFactorization n) {p : ℕ}
    (hp : p ∈ F.exponents.support) : Odd p := (F.prime_of_mem_support p hp).odd_of_ne_two (F.ne_two_of_mem_support p hp)

theorem exponents_ne_zero_of_mem {n : ℤ} (F : OddPrimeFactorization n) {p : ℕ}
    (hp : p ∈ F.exponents.support) : F.exponents p ≠ 0 := Finsupp.mem_support_iff.mp hp

theorem unit_val_eq_or {n : ℤ} (F : OddPrimeFactorization n) :
    (F.sign : ℤ) * 2 ^ F.twoPow = 2 ^ F.twoPow ∨
      (F.sign : ℤ) * 2 ^ F.twoPow = -(2 ^ F.twoPow) := by
  rcases Int.units_eq_one_or F.sign with h|h <;> simp [h]

/-- Two factorizations of the same `n` are equal as soon as their three pieces of data are: the
sign, the exponent of `2` and the odd-prime exponent function determine the factorization. -/
theorem eq_iff {n : ℤ} {F G : OddPrimeFactorization n} :
    F = G ↔
      (F.sign = G.sign ∧ F.twoPow = G.twoPow) ∧ F.exponents = G.exponents := by
  cases F
  cases G
  simp [and_assoc]

theorem eq_of_neZero {n : ℤ} (hn : n ≠ 0) (F G : OddPrimeFactorization n) : F = G := by
  have ht := F.twoPow_eq.trans G.twoPow_eq.symm
  have he := F.exponents_eq.trans G.exponents_eq.symm
  refine eq_iff.mpr ⟨⟨?_,ht⟩,he⟩
  apply Units.ext
  let c : ℤ := 2^G.twoPow * G.exponents.prod (fun p k => oddTwist (p : ℤ)^k)
  have hG : n = (G.sign : ℤ) * c := by simpa [c,mul_assoc] using G.factorization_eq
  have hF : n = (F.sign : ℤ) * c := by simpa [c,mul_assoc,ht,he] using F.factorization_eq
  have hc : c ≠ 0 := by intro h; simp [h,hn] at hG
  exact mul_right_cancel₀ hc (hF.symm.trans hG)

end OddPrimeFactorization

def oddPrimeFactorization (n : ℤ) (hn : n ≠ 0) : OddPrimeFactorization n where
  sign :=
    if 0 ≤ n * ((n.natAbs).factorization.filter (fun p => p ≠ 2)).prod
        (fun p k => oddTwist (p : ℤ) ^ k) then
      (1 : ℤˣ)
    else (-1 : ℤˣ)
  twoPow := (n.natAbs).factorization 2
  exponents := (n.natAbs).factorization.filter (fun p => p ≠ 2)
  prime_of_mem_support p hp := by
    rw [Finsupp.support_filter, Finset.mem_filter] at hp
    exact Nat.prime_of_mem_primeFactors hp.1
  ne_two_of_mem_support p hp := by
    rw [Finsupp.support_filter, Finset.mem_filter] at hp
    exact hp.2
  factorization_eq := by
    let f := n.natAbs.factorization
    let g := f.filter (fun p => p ≠ 2)
    let P : ℤ := g.prod (fun p k => oddTwist (p : ℤ)^k)
    have hf : Finsupp.single 2 (f 2) + g = f := by
      ext p
      by_cases h : p = 2 <;> simp [g, h]
    have hp : 2^(f 2) * g.prod (· ^ ·) = n.natAbs := by
      have h := Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hn)
      change f.prod (· ^ ·) = _ at h
      conv at h => lhs; rw [← hf, Finsupp.prod_add_index' pow_zero pow_add, Finsupp.prod_single_index (pow_zero _)]
      exact h
    have he : n.natAbs = ((2 : ℤ)^(f 2)*P).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow, show P.natAbs = _ from OddPrimeFactorization.twisted_prod_natAbs g]
      exact hp.symm
    change n = ((if 0 ≤ n*P then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) * 2^(f 2) * P
    rcases Int.natAbs_eq_natAbs_iff.mp he with h|h
    · have hsign : 0 ≤ n*P := by
        rw [h]
        simpa [mul_assoc,pow_two] using mul_nonneg (pow_nonneg (by decide : (0:ℤ) ≤ 2) (f 2)) (sq_nonneg P)
      simpa [hsign] using h
    · have hP : P ≠ 0 := by intro hP; simp [hP,hn] at h
      have hsign : ¬ 0 ≤ n*P := by
        rw [h]
        have hp := mul_pos (pow_pos (by decide : (0:ℤ) < 2) (f 2)) (sq_pos_of_ne_zero hP)
        nlinarith
      simpa [hsign] using h

theorem oddPrimeFactorization_spec (n : ℤ) (hn : n ≠ 0) :
    n = ((oddPrimeFactorization n hn).sign : ℤ) * 2 ^ ((n.natAbs).factorization 2) *
      ((n.natAbs).factorization.filter (fun p => p ≠ 2)).prod
        (fun p k => oddTwist (p : ℤ) ^ k) := (oddPrimeFactorization n hn).factorization_eq

end Int
