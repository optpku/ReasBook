/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_17_29_GcdMap

/-!
# Exercise 16.17.29 (Shoup, Exercise 16.52): reduction of gcds modulo primes

Let `g, h ∈ ℤ[X]` be nonzero and let `d` be a greatest common divisor of `g` and `h`. Write
`d̄, ḡ, h̄` for the images of `d, g, h` in `(ZMod p)[X]` under coefficient-wise reduction of
`ℤ → ZMod p` (Shoup, Example 7.47); this is `reduceZMod p`. The gcd in `(ZMod p)[X]` is the
concrete normalized reduced gcd `reduceZModGCD g h`, a monic normalization of
`EuclideanDomain.gcd (ḡ, h̄)`; its gcd properties and normalization are recorded by
`reduceZModGCD_isGCD` and `reduceZModGCD_normalized`.

Because `reduceZModGCD` is monic while the chosen representative `d` need not be, clause (2) is
stated with `Associated`, the faithful reading of the source's "up to multiplication by units".
Its companion `reduceZMod_eq_gcd_of_monic_of_notMem_badPrimes` records the sharp equality when `d`
is additionally monic.

The exceptional set is the explicit finite set `badPrimes g h` of prime divisors of
`|lc g| * |lc h|`; no prime dividing `lc d` is excluded, since the choice of unit multiple of `d`
is irrelevant for an associated-gcd statement. The source's primes are positive, so `p ≠ 0` is
required explicitly; this rules out the degenerate `ZMod 0 = ℤ` case, in which the coefficient
reduction is not a reduction modulo a prime.

`IsGCD` is the divisibility-sense gcd relation of Definition 16.17.2; for a prime `p`, the
gcd-preservation fact `IsGCD.map_toZMod_associated_of_prime_not_dvd_leadingCoeff_mul` records that
`d̄` is associated to a greatest common divisor of `ḡ` and `h̄`. Exactly one declaration carries the
`Exercise 16.17.29` label: the source's two clauses are kept together as the single main atomic
statement `mod_p_dvd_gcd_and_eventually_associated` (the first conjunct is clause (1), the second
is clause (2)); the remaining declarations below are unlabeled companions.
-/

public section

open Ch16 Polynomial

/-- Exercise 16.17.29: let `g, h ∈ ℤ[X]` be nonzero and let `d` be a greatest common divisor of
`g` and `h`. (1) For every prime `p` not dividing `lc g * lc h`, the reduction `d̄` divides
`gcd (ḡ, h̄)`, i.e. the canonical reduced gcd `reduceZModGCD g h`. (2) For every prime
`p ∉ badPrimes g h` (equivalently, every prime dividing neither `lc g` nor `lc h`), the reduction
`d̄` is associated to `gcd (ḡ, h̄)`; in particular all but the finitely many primes in
`badPrimes g h` are good. -/
theorem mod_p_dvd_gcd_and_eventually_associated {g h d : Polynomial ℤ} (hg : g ≠ 0) (hh : h ≠ 0)
    (hd : IsGCD g h d) :
    (∀ p : ℕ, [Fact p.Prime] → p ≠ 0 →
        ¬ (p : ℤ) ∣ g.leadingCoeff * h.leadingCoeff → reduceZMod p d ∣ reduceZModGCD g h) ∧
      (∀ p : ℕ, [Fact p.Prime] → p ≠ 0 → p ∉ badPrimes g h →
        Associated (reduceZMod p d) (reduceZModGCD g h)) :=
  sorry

/-- Clause (1) of Exercise 16.17.29, isolated: for a prime `p ≠ 0` not dividing `lc g * lc h`,
the reduction `d̄` divides the canonical reduced gcd `reduceZModGCD g h`. -/
theorem mod_p_dvd_gcd {g h d : Polynomial ℤ} {p : ℕ} [Fact p.Prime] (hg : g ≠ 0) (hh : h ≠ 0)
    (hd : IsGCD g h d) (hpp : p ≠ 0)
    (hnot : ¬ (p : ℤ) ∣ g.leadingCoeff * h.leadingCoeff) :
    reduceZMod p d ∣ reduceZModGCD g h :=
  sorry

/-- Clause (2) of Exercise 16.17.29, isolated: for a prime `p ≠ 0` outside the finite exceptional
set `badPrimes g h`, the reduction `d̄` is associated to the canonical reduced gcd. -/
theorem eventually_associated_map_gcd {g h d : Polynomial ℤ} (hg : g ≠ 0) (hh : h ≠ 0)
    (hd : IsGCD g h d) {p : ℕ} [Fact p.Prime] (hpp : p ≠ 0) (hp : p ∉ badPrimes g h) :
    Associated (reduceZMod p d) (reduceZModGCD g h) :=
  sorry

/-- Equality specialization of Exercise 16.17.29 (2): if the chosen gcd representative `d` is
monic, then outside `badPrimes g h` the reduction `d̄` equals the canonical monic gcd `ḡ, h̄`. -/
theorem eventually_eq_map_gcd_of_monic {g h d : Polynomial ℤ} (hg : g ≠ 0) (hh : h ≠ 0)
    (hd : IsGCD g h d) (hmonic : d.Monic) {p : ℕ} [Fact p.Prime] (hpp : p ≠ 0)
    (hp : p ∉ badPrimes g h) :
    reduceZMod p d = reduceZModGCD g h :=
  sorry


/-- The reduction of d itself is a valid gcd representative outside finitely
many primes. Its monic normalization equals the canonical monic gcd
(PDF p. 482). -/
theorem eventually_normalized_gcd_of_reduction {g h d : Polynomial ℤ}
    (hg : g ≠ 0) (hh : h ≠ 0) (hd : IsGCD g h d) :
    ∀ (p : ℕ) [Fact p.Prime], p ∉ badPrimes g h →
      IsGCD (reduceZMod p g) (reduceZMod p h) (reduceZMod p d) ∧
      normalize (reduceZMod p d) = reduceZModGCD g h := sorry

end
