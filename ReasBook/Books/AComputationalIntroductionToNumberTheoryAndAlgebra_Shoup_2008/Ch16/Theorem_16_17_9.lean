/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Theorem 16.17.9: Euclid's lemma in a PID

Source (Shoup, Theorem 16.17.9): let `D` be a PID. For all `a, b, c ∈ D` such that `c ∣ a * b`
and `a` and `c` are relatively prime, we have `c ∣ b`.

Translation: in a PID an integral-domain pair "relatively prime" is the Bezout/gcd-1 relation,
i.e. `IsCoprime a c` (`∃ s t, s * a + t * c = 1`). The reusable formal owner is the
`CommSemiring`-level Euclid lemma `IsCoprime.dvd_of_dvd_mul_left`; the source-facing entry below
keeps the source's PID ambient setting and the three named elements `a b c`.
-/

public section

universe u

/-
Theorem 16.17.9: let `D` be a PID. For all `a, b, c ∈ D` such that `c ∣ a * b` and `a` and `c`
are relatively prime, we have `c ∣ b`.
-/
#check (fun {D : Type u} [CommRing D] [IsPrincipalIdealRing D] (a b c : D) =>
  (IsCoprime.dvd_of_dvd_mul_left : IsCoprime c a → c ∣ a * b → c ∣ b))

end
