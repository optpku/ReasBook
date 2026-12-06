/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Eisenstein's criterion over the fraction field of a unique factorization domain

For a unique factorization domain `D` with fraction field `F` and a primitive polynomial
`f ∈ D[X]`, an Eisenstein element `p ∈ D` for `f` (it divides every non-leading term, misses the
leading coefficient, and its square misses the constant coefficient) forces the image of `f` in
`F[X]` to be irreducible. This combines the ideal form of Eisenstein's criterion, applied to the
prime ideal `Ideal.span {p}`, with the Gauss lemma transporting irreducibility of primitive
polynomials to the fraction field.
-/

public section

open Polynomial

variable {D : Type u} {F : Type v}
variable [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
variable [Field F] [Algebra D F] [IsFractionRing D F]

namespace Polynomial

/-- Eisenstein's criterion over the fraction field: let `D` be a unique factorization domain with
fraction field `F`, let `p ∈ D` be prime, and let `f ∈ D[X]` be primitive of positive degree with
`p` not dividing the leading coefficient, `p` dividing every coefficient below
the degree (including the constant term), and `p ^ 2` not dividing the constant coefficient. Then the image
`f.map (algebraMap D F)` is irreducible in `F[X]`.

Divisibility and its negation are expressed through `Ideal.span {p}` and its square: `p ∣ c` is
`c ∈ Ideal.span {p}` and `p ^ 2 ∤ c₀` is `f.coeff 0 ∉ Ideal.span {p} ^ 2`. -/
theorem irreducible_map_of_eisenstein {f : Polynomial D} {p : D}
    (hp : Prime p) (hprim : f.IsPrimitive) (hdeg : 0 < f.degree)
    (hfl : f.leadingCoeff ∉ Ideal.span ({p} : Set D))
    (hlow : ∀ n : ℕ, n < f.degree → f.coeff n ∈ Ideal.span ({p} : Set D))
    (h0 : f.coeff 0 ∉ Ideal.span ({p} : Set D) ^ 2) :
    Irreducible (f.map (algebraMap D F)) :=
  sorry

end Polynomial

end
