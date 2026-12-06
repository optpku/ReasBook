/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Theorem 16.17.14: the product of primitive polynomials is primitive

Source (Shoup, Theorem 16.17.14 / 16.46). If `D` is a UFD and `g, h ∈ D[X]` are primitive, then
`gh ∈ D[X]` is primitive. Mathlib's canonical product theorem is `Polynomial.IsPrimitive.mul`, which
lives at the level of a `NormalizedGCDMonoid`. A unique factorization monoid carries a canonical
strong normalization (`UniqueFactorizationMonoid.strongNormalizationMonoid`) and hence a normalized
GCD structure (`UniqueFactorizationMonoid.toNormalizedGCDMonoid`), which is the bridge used in the
source-facing specialization below. The labeled `#check` block records the direct canonical reuse.
-/

public section

open Polynomial

variable {D : Type u} [CommRing D] [UniqueFactorizationMonoid D]

/-- **Theorem 16.17.14**: let `D` be a UFD, and let `g, h ∈ D[X]` be primitive `D`-polynomials
(every element of `D` dividing the polynomial is a unit). Then the product `g * h` is primitive.
This is `Polynomial.IsPrimitive.mul`, transported through the canonical normalized-GCD structure
that a UFD carries. -/
theorem Polynomial.IsPrimitive.mul_of_uniqueFactorizationMonoid {g h : D[X]}
    (hg : g.IsPrimitive) (hh : h.IsPrimitive) : (g * h).IsPrimitive :=
  by
    classical
    letI : StrongNormalizationMonoid D := UniqueFactorizationMonoid.strongNormalizationMonoid
    letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid D
    exact hg.mul hh

end

-- Canonical owner of the product-of-primitive-polynomials law, reused directly.
#check @Polynomial.IsPrimitive.mul
#check @Polynomial.isPrimitive_iff_isUnit_of_C_dvd
#check @UniqueFactorizationMonoid.strongNormalizationMonoid
#check @UniqueFactorizationMonoid.toNormalizedGCDMonoid
