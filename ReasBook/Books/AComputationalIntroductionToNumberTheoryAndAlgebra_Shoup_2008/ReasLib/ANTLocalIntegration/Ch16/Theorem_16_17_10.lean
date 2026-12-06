/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Theorem 16.17.10: irreducible elements of a PID divide one factor

Source (Shoup, Theorem 16.17.10): let `D` be a PID. If `p ∈ D` is irreducible and `p ∣ a * b`,
then `p ∣ a` or `p ∣ b`.

Translation: a principal ideal domain is a unique factorization monoid, where irreducibility
and primality agree (`UniqueFactorizationMonoid.irreducible_iff_prime`); the disjunction is then
the canonical `Prime.dvd_or_dvd`. The source-facing entry keeps the PID ambience and the named
elements `p`, `a`, `b`.
-/

public section

variable {D : Type u} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]

/-- Theorem 16.17.10: let `D` be a PID. If `p ∈ D` is irreducible and `p ∣ ab`, then `p ∣ a` or
`p ∣ b`. -/
theorem IsPrincipalIdealRing.irreducible_dvd_or_dvd {p a b : D} (hp : Irreducible p)
    (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  sorry

/-- Companion to Theorem 16.17.10: every irreducible element of a PID is prime, so downstream
statements phrased with `Prime` can consume an irreducibility hypothesis. -/
theorem IsPrincipalIdealRing.irreducible_prime {p : D} (hp : Irreducible p) : Prime p :=
  sorry

end
