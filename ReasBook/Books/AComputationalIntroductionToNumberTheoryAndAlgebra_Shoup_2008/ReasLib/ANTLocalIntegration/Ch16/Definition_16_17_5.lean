/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.Content
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_3

/-!
# Definition 16.17.5: primitive polynomials and the content/primitive-part decomposition

Source (Shoup, Definition 16.17.5). Let `D` be an integral domain. A non-zero polynomial
`f ∈ D[X]` is **primitive** if the only elements of `D` that divide `f` are units. If `D` is a
UFD, then every non-zero `f ∈ D[X]` can be written as `f = c·f'` with `c ∈ D` and `f' ∈ D[X]`
primitive — take `c` to be a greatest common divisor of all the coefficients of `f`.

Translation. Mathlib already owns both clauses canonically:

* the defining clause is `Polynomial.IsPrimitive`, whose definition is literally
  `∀ r, C r ∣ p → IsUnit r`; a constant `C r` divides `f` exactly when the element `r ∈ D`
  divides `f`, so "the only elements of `D` dividing `f` are units" is this predicate verbatim;
* the decomposition clause is `Polynomial.eq_C_content_mul_primPart`,
  `f = C f.content * f.primPart`, where `Polynomial.content f` is the gcd of the coefficients of
  `f` and `f.primPart` is primitive (`Polynomial.isPrimitive_primPart`).

No new owner is introduced: the labeled entries below are the source-facing restatements of these
two clauses, and the canonical `#check` block records the direct reuse.
-/

public section

open Polynomial

variable {R : Type u}

/-- **Definition 16.17.5 (1)**: a non-zero `f ∈ D[X]` is **primitive** when the only elements of
`D` dividing `f` are units. This is Shoup's defining clause; it is `Polynomial.IsPrimitive`
(`∀ r, C r ∣ f → IsUnit r`), since a constant `C r` divides `f` exactly when `r` divides
`f`. -/
theorem Polynomial.isPrimitive_iff_only_unit_dvd [CommSemiring R] (f : R[X]) :
    f.IsPrimitive ↔ ∀ c : R, C c ∣ f → IsUnit c :=
  sorry

/-- **Definition 16.17.5 (2)**: over a UFD (here `[CommRing R] [NormalizedGCDMonoid R]`, the level
at which mathlib's content API lives) every non-zero `f ∈ D[X]` factors as `f = c·f'` with
`c ∈ D` and `f'` primitive; the source's "greatest common divisor of all the coefficients" is
`Polynomial.content f`, and `f' = f.primPart` is primitive. -/
theorem Polynomial.eq_C_content_mul_primPart_isPrimitive [CommRing R] [NormalizedGCDMonoid R]
    (f : R[X]) (hf : f ≠ 0) :
    f = C f.content * f.primPart ∧ f.primPart.IsPrimitive :=
  sorry

end

-- Canonical owners of the source's two clauses, reused directly (no new declaration).
#check @Polynomial.IsPrimitive
#check @Polynomial.isPrimitive_iff_isUnit_of_C_dvd
#check @Polynomial.content
#check @Polynomial.primPart
#check @Polynomial.isPrimitive_primPart
#check @Polynomial.eq_C_content_mul_primPart
#check @Polynomial.content_dvd_coeff
#check @Polynomial.isPrimitive_iff_content_eq_one
#check @Polynomial.IsPrimitive.content_eq_one
