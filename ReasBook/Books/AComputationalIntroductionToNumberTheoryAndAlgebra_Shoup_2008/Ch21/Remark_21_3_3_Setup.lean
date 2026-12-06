/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Size

/-!
# The AKS correctness-stage setup and assumptions

This module owns the standing vocabulary for the correctness stage
(Shoup, Chapter 21, "21.2.2 Correctness") of the Agrawal–Kayal–Saxena primality test.
The abstract assumptions (A0)–(A5) recorded there are:

* `(A0)` `n > 1`, `r > 1`, `ℓ ≥ 1` are integers, `p` is a prime dividing `n`, and `gcd(n, r) = 1`;
* `(A1)` `n` is not a prime power;
* `(A2)` `p > r`;
* `(A3)` `(X + j)^n ≡ X^n + j (mod X^r − 1)` for `j = 1, …, ℓ`, in the ring `Z_p[X]`;
* `(A4)` the multiplicative order of `[n]_r ∈ Z_r^*` is greater than `4·len(n)^2`;
* `(A5)` `ℓ > 2·len(n)·⌊r^(1/2)⌋`.

Assumption `(A0)` is the permanent standing context, so it is bundled into the data-carrying
structure `AKSSetup`; the remaining assumptions are `Prop`-valued predicates over an `AKSSetup`.
The residue `[n]_r ∈ Z_r^*` is realised as `ZMod.unitOfCoprime n h` with `h : n.Coprime r`, which is
exactly the source's `[n]_r` under `gcd(n, r) = 1`; `len(·)` follows the repository convention
`len a = Nat.size a`. This is the primitive module that later items invoke assumption by assumption.
-/

public section

/-- The standing setup `(A0)` of the correctness stage of Algorithm AKS: integers `n, r, ℓ` with
`n > 1`, `r > 1`, `ℓ ≥ 1`, a prime `p` dividing `n`, and `gcd(n, r) = 1`.

The fields `h_prime`, `h_dvd`, `h_coprime`, `h_n`, `h_r`, `h_ell` are the source's side conditions
`p` prime, `p ∣ n`, `gcd(n, r) = 1`, `n > 1`, `r > 1`, `ℓ ≥ 1`. -/
structure AKSSetup where
  /-- The integer `n` under test. -/
  n : ℕ
  /-- The parameter `r > 1` found in step 2 of the algorithm. -/
  r : ℕ
  /-- The bound `ℓ ≥ 1` on the range of exponents in step 5. -/
  ell : ℕ
  /-- A prime divisor `p` of `n`; the choice does not matter. -/
  p : ℕ
  /-- `p` is prime. -/
  h_prime : Nat.Prime p
  /-- `p` divides `n`. -/
  h_dvd : p ∣ n
  /-- `gcd(n, r) = 1`, so that `[n]_r` is a unit of `Z_r`. -/
  h_coprime : Nat.Coprime n r
  /-- `n > 1`. -/
  h_n : 1 < n
  /-- `r > 1`. -/
  h_r : 1 < r
  /-- `ℓ ≥ 1`. -/
  h_ell : 1 ≤ ell

namespace AKS

/-- Constructor-facing introduction of `AKSSetup` from the raw data `n, r, ℓ, p` together with the
`(A0)` facts `p` prime, `p ∣ n`, `gcd(n, r) = 1`, `n > 1`, `r > 1`, `ℓ ≥ 1`. -/
def AKSSetup.of (n r ell p : ℕ) (h_prime : Nat.Prime p) (h_dvd : p ∣ n)
    (h_coprime : Nat.Coprime n r) (h_n : 1 < n) (h_r : 1 < r) (h_ell : 1 ≤ ell) : AKSSetup :=
  ⟨n, r, ell, p, h_prime, h_dvd, h_coprime, h_n, h_r, h_ell⟩

end AKS

open AKS

/-- `(A1)`: the integer `n` is not a prime power. -/
def AKSSetup.NotPrimePower (S : AKSSetup) : Prop := ¬ IsPrimePow S.n

/-- `(A2)`: the prime `p` exceeds `r`, i.e. every prime factor of `n` is greater than `r`. -/
def AKSSetup.PrimeGtR (S : AKSSetup) : Prop := S.r < S.p

/-- `(A3)`: the congruences `(X + j)^n ≡ X^n + j (mod X^r − 1)` hold in `Z_p[X]` for
`j = 1, …, ℓ`.

Formally, for each `j` in `Finset.Icc 1 S.ell` the two polynomials `(X + j)^n` and `X^n + j` have
the same image in the quotient `Z_p[X] ⧸ (X^r − 1)`, i.e. they are congruent modulo `X^r − 1`. -/
noncomputable def AKSSetup.CongruencesHold (S : AKSSetup) : Prop :=
  ∀ j ∈ Finset.Icc 1 S.ell,
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ S.r - 1} : Set (Polynomial (ZMod S.p))))
        ((Polynomial.X + Polynomial.C (j : ZMod S.p)) ^ S.n)
      = Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ S.r - 1} : Set (Polynomial (ZMod S.p))))
        (Polynomial.X ^ S.n + Polynomial.C (j : ZMod S.p))

/-- `(A4)`: the multiplicative order of `[n]_r ∈ Z_r^*` is greater than `4·len(n)^2`.

The residue `[n]_r` is the unit `ZMod.unitOfCoprime n S.h_coprime` of `ZMod S.r`, and `len(n)` is
`Nat.size S.n`. -/
noncomputable def AKSSetup.OrderGt (S : AKSSetup) : Prop :=
  4 * (Nat.size S.n) ^ 2 < orderOf (ZMod.unitOfCoprime S.n S.h_coprime)

/-- `(A5)`: `ℓ > 2·len(n)·⌊r^(1/2)⌋`, with `len(n) = Nat.size S.n` and
`⌊r^(1/2)⌋ = Nat.sqrt S.r`. -/
def AKSSetup.LengthGt (S : AKSSetup) : Prop := 2 * Nat.size S.n * Nat.sqrt S.r < S.ell

namespace AKSSetup

/-- Unfolding specification of `(A1)`: `S` is not a prime power exactly when `S.n` is not a prime
power. -/
theorem notPrimePower_spec (S : AKSSetup) : S.NotPrimePower ↔ ¬ IsPrimePow S.n :=
  sorry

/-- Unfolding specification of `(A2)`: `S.PrimeGtR` is exactly `S.r < S.p`. -/
theorem primeGtR_spec (S : AKSSetup) : S.PrimeGtR ↔ S.r < S.p :=
  sorry

/-- Unfolding specification of `(A3)`: `S.CongruencesHold` is exactly the family of quotient
identities `(X + j)^n = X^n + j` in `Z_p[X] ⧸ (X^r − 1)` for `j = 1, …, ℓ`. -/
theorem congruencesHold_spec (S : AKSSetup) :
    S.CongruencesHold ↔
      ∀ j ∈ Finset.Icc 1 S.ell,
        Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ S.r - 1} : Set (Polynomial (ZMod S.p))))
            ((Polynomial.X + Polynomial.C (j : ZMod S.p)) ^ S.n)
          = Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ S.r - 1} : Set (Polynomial (ZMod S.p))))
            (Polynomial.X ^ S.n + Polynomial.C (j : ZMod S.p)) :=
  sorry

/-- Unfolding specification of `(A4)`: `S.OrderGt` is exactly the bound
`4·len(n)^2 < order of [n]_r`. -/
theorem orderGt_spec (S : AKSSetup) :
    S.OrderGt ↔ 4 * (Nat.size S.n) ^ 2 < orderOf (ZMod.unitOfCoprime S.n S.h_coprime) :=
  sorry

/-- Unfolding specification of `(A5)`: `S.LengthGt` is exactly `2·len(n)·⌊r^(1/2)⌋ < ℓ`. -/
theorem lengthGt_spec (S : AKSSetup) :
    S.LengthGt ↔ 2 * Nat.size S.n * Nat.sqrt S.r < S.ell :=
  sorry

end AKSSetup

end
