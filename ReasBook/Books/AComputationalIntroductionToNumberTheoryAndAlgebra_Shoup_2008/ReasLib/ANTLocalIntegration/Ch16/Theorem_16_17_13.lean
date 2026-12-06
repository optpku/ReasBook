/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Units

/-!
# Theorem 16.17.13: irreducible elements of a UFD act primally in `D[X]`

Source (Shoup, Theorem 16.17.13, whose body calls it Theorem 16.45): let `D` be a UFD, let `p` be
irreducible in `D`, and let `g h ∈ D[X]`. Then `p ∣ gh` implies `p ∣ g` or `p ∣ h`.

The source writes divisibility `p ∣ f` for a polynomial `f` with the coefficient-wise meaning
"every coefficient of `f` is divisible by `p`", which in `D[X]` is divisibility by the constant
polynomial `C p`. The main theorem below states the statement in
the canonical `D[X]` form, and mathlib's `Polynomial.C_dvd_iff_dvd_coeff` recovers the
coefficient-wise reading.

Here `D` is a commutative ring carrying the canonical ambient interface
`UniqueFactorizationMonoid`, which gives `D[X]` its UFD structure by
`Polynomial.uniqueFactorizationMonoid`; every irreducible element of a UFD is prime.
The companion `irreducible_prime_C` exposes primeness of the constant polynomial `C p` in
`D[X]`, and `C_dvd_or_dvd_of_irreducible_coeff` states the same result coefficientwise.
-/

open Polynomial

namespace Polynomial

public section

variable {D : Type u} [CommRing D] [UniqueFactorizationMonoid D]

/-- If `D` is a UFD and `p ∈ D` is irreducible, then the constant polynomial `C p` is prime in
`D[X]`. This is the polynomial-ring form of `UniqueFactorizationMonoid.irreducible_iff_prime`. -/
theorem irreducible_prime_C {p : D} (hp : Irreducible p) : Prime (C p : D[X]) :=
  Polynomial.prime_C_iff.mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp)

/-- Theorem 16.17.13: if `D` is a UFD, `p` is irreducible in `D`, and `g h ∈ D[X]`, then
`p ∣ gh` implies `p ∣ g` or `p ∣ h`, where `p ∣ f` is divisibility by the constant polynomial
`C p` in `D[X]`. -/
theorem C_dvd_or_dvd_of_irreducible {p : D} (hp : Irreducible p) {g h : D[X]}
    (hdvd : C p ∣ g * h) : C p ∣ g ∨ C p ∣ h :=
  (Polynomial.prime_C_iff.mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp)).dvd_mul.mp hdvd

/-- Coefficientwise form of the divisibility statement in Theorem 16.17.13: if `p` is irreducible
in a UFD `D` and `p` divides every coefficient of `g * h`, then `p` divides every coefficient of
`g` or every coefficient of `h`. This is the source's literal reading of divisibility by `C p`. -/
theorem C_dvd_or_dvd_of_irreducible_coeff {p : D} (hp : Irreducible p) {g h : D[X]}
    (hdvd : ∀ n, p ∣ (g * h).coeff n) :
    (∀ n, p ∣ g.coeff n) ∨ (∀ n, p ∣ h.coeff n) :=
  by
    have hd : C p ∣ g * h := (Polynomial.C_dvd_iff_dvd_coeff p (g * h)).mpr hdvd
    exact ((Polynomial.prime_C_iff.mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp)).dvd_mul.mp hd).imp (Polynomial.C_dvd_iff_dvd_coeff p g).mp (Polynomial.C_dvd_iff_dvd_coeff p h).mp

end

end Polynomial
