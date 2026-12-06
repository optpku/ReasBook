/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.NumDen

/-!
# Assumption 16.17.1: primitive integral representatives of `F[X]`

Source (Shoup, Assumption 16.17.1). Let `D` be a UFD with field of fractions `F`. Every non-zero
`f ∈ F[X]` can be written as `f = (c/d) • f'`, with `c d ∈ D`, `d ≠ 0`, and `f' ∈ D[X]` primitive.
Clearing denominators gives `d • f = f'' ∈ D[X]`, and taking `c` a gcd of the coefficients of `f''`
gives `f'' = c • f'` with `f'` primitive. Dividing `c` and `d` by a common gcd, one may assume `c`
and `d` relatively prime.

Translation. `F` is any `D`-algebra `K` with `[Algebra D K] [IsFractionRing D K]`, matching the
surface of the Gauss-lemma API; `d • f` is `C (algebraMap D K d) * f`; `f'' = c • f'` is
`f'' = C c * f'`; "primitive" is `Polynomial.IsPrimitive` (Definition 16.17.5); and "relatively
prime" is `IsRelPrime c d`. The main labeled theorem is
`Polynomial.exists_eq_smul_map_of_isPrimitive`. The unlabeled companions record the
`FractionRing D` specialization and the exact clearing-denominators/content step.
-/

public section

open Polynomial

variable {D : Type u} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]

/-- **Assumption 16.17.1**: for a UFD `D` with a fraction field `K` (i.e.
`[Algebra D K] [IsFractionRing D K]`), every non-zero `f ∈ K[X]` is a `K`-scalar multiple of the
image of a non-zero primitive polynomial `f' ∈ D[X]`, the scalar having the form `c/d` with
`d ≠ 0`, and `c`, `d` choosable relatively prime. -/
theorem Polynomial.exists_eq_smul_map_of_isPrimitive {K : Type u} [Field K] [Algebra D K]
    [IsFractionRing D K] (f : K[X]) (hf : f ≠ 0) :
    ∃ (c d : D) (f' : D[X]),
      d ≠ 0 ∧ f' ≠ 0 ∧ f'.IsPrimitive ∧ IsRelPrime c d ∧
        f = C (algebraMap D K c / algebraMap D K d) * f'.map (algebraMap D K) :=
  sorry

/-- **Assumption 16.17.1**, for the canonical fraction field `FractionRing D`: a non-zero
`f ∈ (FractionRing D)[X]` is a `(c/d)`-multiple of the image of a non-zero primitive
`f' ∈ D[X]`, with `c d ∈ D`, `d ≠ 0` and `c`, `d` relatively prime. -/
theorem Polynomial.exists_eq_smul_map_fractionRing (f : (FractionRing D)[X]) (hf : f ≠ 0) :
    ∃ (c d : D) (f' : D[X]),
      d ≠ 0 ∧ f' ≠ 0 ∧ f'.IsPrimitive ∧ IsRelPrime c d ∧
        f = C (algebraMap D (FractionRing D) c / algebraMap D (FractionRing D) d) *
          f'.map (algebraMap D (FractionRing D)) :=
  sorry

/-- Clearing denominators: a non-zero `f ∈ K[X]` over a fraction field `K` of `D` admits
`d ≠ 0` in `D` and `f'' ∈ D[X]` with `C (algebraMap D K d) * f = f''.map (algebraMap D K)`. -/
theorem Polynomial.exists_denom_smul_eq_map {K : Type u} [Field K] [Algebra D K]
    [IsFractionRing D K] (f : K[X]) :
    ∃ (d : D) (f'' : D[X]), d ≠ 0 ∧
      C (algebraMap D K d) * f = f''.map (algebraMap D K) :=
  sorry

/-- The content step: over `D` with `[CommRing D] [NormalizedGCDMonoid D]` (the level of mathlib's
content API, supplied by a UFD after normalization), a non-zero `p ∈ D[X]` is `p = C c * q` with
`q ∈ D[X]` primitive, and `c`, `d` may be taken relatively prime; canonically this is the
content/primitive-part decomposition `p = C p.content * p.primPart` with `p.primPart` primitive. -/
theorem Polynomial.exists_eq_C_content_mul_primPart [NormalizedGCDMonoid D] (p : D[X])
    (hp : p ≠ 0) :
    (∃ (c : D) (q : D[X]), q ≠ 0 ∧ q.IsPrimitive ∧ IsRelPrime c (1 : D) ∧ p = C c * q) ∧
      p = C p.content * p.primPart ∧ p.primPart.IsPrimitive :=
  sorry
