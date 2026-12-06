/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Theorem 16.7.5: an irreducible polynomial divides one factor of a product

Source (Shoup, Theorem 16.15). For a field `F`, an irreducible `p : F[X]` and
`g h : F[X]`, `p ∣ g * h` implies `p ∣ g` or `p ∣ h`.

Translation. Irreducibility is the canonical mathlib owner `Irreducible` (as in
`Ch16/Definition_16_16_1.lean`). Over a field, `F[X]` is a Euclidean domain
(`Polynomial.instEuclideanDomain`), hence a unique factorization monoid, so irreducibles are
prime (`Irreducible.prime`) and `Prime.dvd_or_dvd` yields the source's disjunction. The
companion `Polynomial.irreducible_prime` exposes the reusable prime view of irreducibility in
`F[X]` for downstream theorems whose hypotheses ask for `Prime p`.
-/

open Polynomial

public section

/-- Theorem 16.7.5 (Shoup, Theorem 16.15): if `p : F[X]` is irreducible and `p ∣ g * h`,
then `p ∣ g` or `p ∣ h`. -/
theorem Polynomial.irreducible_dvd_or_dvd {F : Type u} [Field F] {p g h : Polynomial F}
    (hp : Irreducible p) (hdvd : p ∣ g * h) : p ∣ g ∨ p ∣ h :=
  (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).dvd_mul.mp hdvd

/-- Companion to Theorem 16.7.5: every irreducible polynomial over a field is prime, so
downstream hypotheses phrased with `Prime` can consume `Irreducible`. -/
theorem Polynomial.irreducible_prime {F : Type u} [Field F] {p : Polynomial F}
    (hp : Irreducible p) : Prime p :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp hp

end
