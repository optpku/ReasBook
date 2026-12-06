/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Theorem 16.17.15: a primitive integral factor of an integral polynomial is integral

Source (Shoup, Theorem 16.17.15 / 16.47). Let `D` be a UFD with field of fractions `F`. If
`f, g ∈ D[X]` and `h ∈ F[X]` are non-zero polynomials with `f = gh` and `g` primitive, then
`h ∈ D[X]`.

Translation. `F` is any `D`-algebra with `[Algebra D F] [IsFractionRing D F]`, matching the
Gauss-lemma API. Membership `h ∈ D[X]` is expressed as `h ∈ Polynomial.lifts (algebraMap D F)`,
and the product `gh` lives in `F[X]` as
`f.map (algebraMap D F) = g.map (algebraMap D F) * h`. The canonical general owner is
`Polynomial.IsPrimitive.map_mul_mem_lifts_iff`; the labeled theorem below is its UFD/fraction-ring
specialization.
-/

public section

open Polynomial

variable {D : Type u} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
variable {F : Type v} [Field F] [Algebra D F] [IsFractionRing D F]

/-- **Theorem 16.17.15**: let `D` be a UFD with a fraction field `F`, and let `f, g ∈ D[X]` and
`h ∈ F[X]` be non-zero with `g` primitive and `f = g h` in `F[X]`. Then `h` is the image of a
polynomial in `D[X]`, i.e. `h ∈ Polynomial.lifts (algebraMap D F)`. -/
theorem Polynomial.IsPrimitive.map_mul_mem_lifts_of_uniqueFactorizationMonoid
    {f : D[X]} {g : D[X]} {r : F[X]} (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hr0 : r ≠ 0)
    (hg : g.IsPrimitive) (hfg : f.map (algebraMap D F) = g.map (algebraMap D F) * r) :
    r ∈ Polynomial.lifts (algebraMap D F) :=
  by
    apply hg.map_mul_mem_lifts_iff.mp
    exact ⟨f, hfg⟩

end

-- Canonical general owner reused by the labeled theorem, and the witness form of `h ∈ D[X]`.
#check @Polynomial.IsPrimitive.map_mul_mem_lifts_iff
#check @Polynomial.mem_lifts
#check @UniqueFactorizationMonoid.toNormalizedGCDMonoid
