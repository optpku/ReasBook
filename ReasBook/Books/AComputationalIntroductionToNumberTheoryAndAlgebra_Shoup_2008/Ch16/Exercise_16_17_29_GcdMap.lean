/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_2
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.NumberTheory.Divisors

/-!
# Reduction of integer-polynomial gcds modulo primes

Supporting API for Shoup, Exercise 16.52 (= Exercise 16.17.29): for nonzero `g, h ∈ ℤ[X]` with
`d` a greatest common divisor (in the divisibility sense of Definition 16.17.2) and `p` a prime
not dividing `lc g * lc h`, the coefficient-wise reduction `d̄ ∈ (ZMod p)[X]` divides
`gcd (ḡ, h̄)`; for all but finitely many primes `p`, the reduction of `d` is associated to the
canonical normalized gcd of the reductions.

The finite excluded set also includes prime divisors of a positive integer
Bézout multiplier. Leading coefficients alone do not suffice (for example,
X and X+2 acquire a common factor modulo 2). The associated form is
independent of representatives, and normalization gives equality to the
monic gcd.
-/

public section

open Ch16 Polynomial

namespace IsGCD

variable {α : Type u} [CommRing α] [IsDomain α] [NormalizedGCDMonoid α]

/-- Two greatest common divisors of the same pair are associated: the source's gcd is unique up
to multiplication by a unit (Definition 16.17.2), and canonical gcds are normalized. -/
theorem to_gcd_associated {a b d e : α} (hd : IsGCD a b d) (he : IsGCD a b e) :
    Associated d e :=
  sorry

/-- The canonical normalized gcd of `a` and `b` is associated to any divisibility-sense greatest
common divisor `d` of `a` and `b`. -/
theorem associated_gcd {a b d : α} (hd : IsGCD a b d) :
    Associated d (GCDMonoid.gcd a b) :=
  sorry

end IsGCD

/-- Coefficient-wise reduction of `ℤ[X]` into `(ZMod p)[X]`, i.e. the image under the natural
map `ℤ → ZMod p` extended coefficient-wise (Shoup, Example 7.47). -/
noncomputable abbrev reduceZMod (p : ℕ) (f : Polynomial ℤ) : Polynomial (ZMod p) :=
  f.map (Int.castRingHom (ZMod p))

/-- Coefficient-wise reduction into `(ZMod p)[X]` of the canonical gcd, together with the
normalization fact that it is a fixed representative of its associate class, used to compare it
with the reduction of an arbitrary gcd witness `d`. -/
noncomputable def reduceZModGCD {p : ℕ} [Fact p.Prime] (g h : Polynomial ℤ) :
    Polynomial (ZMod p) :=
  if g = 0 then reduceZMod p h
  else if h = 0 then reduceZMod p g
  else
    C ((EuclideanDomain.gcd (reduceZMod p g) (reduceZMod p h)).leadingCoeff⁻¹) *
      EuclideanDomain.gcd (reduceZMod p g) (reduceZMod p h)

/-- The canonical reduced gcd is a greatest common divisor of the reductions of `g` and `h`. -/
theorem reduceZModGCD_isGCD {g h : Polynomial ℤ} (hg : g ≠ 0) (hh : h ≠ 0)
    {p : ℕ} [Fact p.Prime] :
    IsGCD (reduceZMod p g) (reduceZMod p h) (reduceZModGCD g h) :=
  sorry

/-- The canonical reduced gcd is the concrete normalized representative: it is the monic
normalization `lc⁻¹ * gcd` of its underlying Euclidean gcd in `(ZMod p)[X]`. -/
theorem reduceZModGCD_normalized {g h : Polynomial ℤ} (hg : g ≠ 0) (hh : h ≠ 0) {p : ℕ}
    [Fact p.Prime] :
    reduceZModGCD (p := p) g h =
      C ((EuclideanDomain.gcd (reduceZMod p g) (reduceZMod p h)).leadingCoeff⁻¹) *
        EuclideanDomain.gcd (reduceZMod p g) (reduceZMod p h) :=
  sorry

/-- If `p` is prime and `p ∤ lc g * lc h`, then `p` does not divide either leading coefficient,
so both leading coefficients survive the coefficient reduction modulo `p`. -/
theorem prime_not_dvd_leadingCoeff_of_not_dvd_mul {g h : Polynomial ℤ} {p : ℕ}
    (hp : Nat.Prime p) (hnot : ¬ (p : ℤ) ∣ g.leadingCoeff * h.leadingCoeff) :
    ¬ (p : ℤ) ∣ g.leadingCoeff ∧ ¬ (p : ℤ) ∣ h.leadingCoeff :=
  sorry

/-- Source conclusion (first clause) in canonical form: for `p` prime with `p ∤ lc g * lc h`, the
reduction of `d` divides the canonical gcd of the reductions of `g` and `h` in `(ZMod p)[X]`. -/
theorem reduceZMod_dvd_gcd_of_prime_not_dvd_leadingCoeff_mul {g h d : Polynomial ℤ} (hg : g ≠ 0)
    (hh : h ≠ 0) (hd : IsGCD g h d) {p : ℕ} [Fact p.Prime]
    (hnot : ¬ (p : ℤ) ∣ g.leadingCoeff * h.leadingCoeff) :
    reduceZMod p d ∣ reduceZModGCD g h :=
  sorry

/-- A positive common denominator for rational Bézout coefficients for the
integer gcd. Clearing denominators yields a polynomial relation in ℤ[X]. -/
def IsGcdBezoutMultiplier (g h : Polynomial ℤ) (m : ℕ) : Prop :=
  0 < m ∧ ∃ s t : Polynomial ℤ, g * s + h * t = C (m : ℤ) * gcd g h

theorem exists_gcdBezoutMultiplier (g h : Polynomial ℤ) :
    ∃ m : ℕ, IsGcdBezoutMultiplier g h m := sorry

noncomputable def gcdBezoutMultiplier (g h : Polynomial ℤ) : ℕ :=
  open Classical in
  Nat.find (exists_gcdBezoutMultiplier g h)

theorem gcdBezoutMultiplier_spec (g h : Polynomial ℤ) :
    IsGcdBezoutMultiplier g h (gcdBezoutMultiplier g h) := by
  classical
  exact Nat.find_spec (exists_gcdBezoutMultiplier g h)

/-- The finite exceptional set covers primes dividing a leading coefficient
or the chosen Bézout multiplier. -/
noncomputable def badPrimes (g h : Polynomial ℤ) : Finset ℕ :=
  (Nat.divisors
    (Int.natAbs g.leadingCoeff * Int.natAbs h.leadingCoeff * gcdBezoutMultiplier g h)).filter
    Nat.Prime

theorem mem_badPrimes_iff {g h : Polynomial ℤ} (hg : g ≠ 0) (hh : h ≠ 0)
    {p : ℕ} (hp : Nat.Prime p) :
    p ∈ badPrimes g h ↔
      p ∣ Int.natAbs g.leadingCoeff ∨ p ∣ Int.natAbs h.leadingCoeff ∨
        p ∣ gcdBezoutMultiplier g h := sorry

theorem not_dvd_natAbs_leadingCoeff_of_notMem_badPrimes
    {g h : Polynomial ℤ} (hg : g ≠ 0) (hh : h ≠ 0)
    {p : ℕ} (hp : Nat.Prime p) (hbad : p ∉ badPrimes g h) :
    ¬ p ∣ Int.natAbs g.leadingCoeff ∧ ¬ p ∣ Int.natAbs h.leadingCoeff := sorry

theorem map_toZMod_associated_of_notMem_badPrimes {g h d : Polynomial ℤ}
    (hg : g ≠ 0) (hh : h ≠ 0) (hd : IsGCD g h d)
    {p : ℕ} [Fact p.Prime] (hp : p ∉ badPrimes g h) :
    Associated (reduceZMod p d) (reduceZModGCD g h) := sorry

/-- Equality form of the eventual reduction: if `d` is monic and `p` is prime outside
`badPrimes g h`, then the reduction of `d` is the canonical monic gcd of the reductions of `g`
and `h`. The monicity hypothesis is the source-justified normalization condition; without it the
reduction of `d` is only associated to `reduceZModGCD`. -/
theorem reduceZMod_eq_gcd_of_monic_of_notMem_badPrimes {g h d : Polynomial ℤ} (hg : g ≠ 0)
    (hh : h ≠ 0) (hd : IsGCD g h d) (hmonic : d.Monic) {p : ℕ} [Fact p.Prime]
    (hp : p ∉ badPrimes g h) :
    reduceZMod p d = reduceZModGCD g h :=
  sorry

end
