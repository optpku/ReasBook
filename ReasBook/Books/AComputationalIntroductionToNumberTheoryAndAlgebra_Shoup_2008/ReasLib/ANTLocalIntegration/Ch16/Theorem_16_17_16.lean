/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Content

/-!
# Theorem 16.17.16: irreducibility survives extension to the fraction field

Source (Shoup, Theorem 16.17.16 = 16.48). Let `D` be a UFD with field of fractions `F`. If
`f ∈ D[X]` has `deg f > 0` and is irreducible in `D[X]`, then `f` is also irreducible in
`F[X]`.

Translation. The fraction field is modeled by the canonical fraction-ring interface
`[Algebra D F] [IsFractionRing D F]`, and "`f` considered in `F[X]`" is
`f.map (algebraMap D F)`. Only the "if" direction is stated, as in the source: the converse needs
`f` primitive rather than merely irreducible, and is Gauss's lemma
(`Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map`).

The canonical tool is `Polynomial.IsPrimitive.irreducible_of_irreducible_map_of_injective`: by
Gauss's lemma an irreducible polynomial of positive degree over a domain is primitive, and
`algebraMap D F` is injective, so irreducibility of `f` over `D` transports to irreducibility
of `f.map (algebraMap D F)` over `F`.
-/

public section

open Polynomial

variable {D : Type u} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
variable {F : Type v} [Field F] [Algebra D F] [IsFractionRing D F]

/-- **Theorem 16.17.16**: let `D` be a UFD with fraction field `F`. If `f ∈ D[X]` has
`0 < f.degree` and is irreducible in `D[X]`, then `f.map (algebraMap D F)` is irreducible
in `F[X]`. -/
theorem Polynomial.irreducible_map_of_irreducible_of_uniqueFactorizationMonoid {f : D[X]}
    (hdeg : 0 < f.degree) (hirr : Irreducible f) : Irreducible (f.map (algebraMap D F)) :=
  by
    classical
    letI : StrongNormalizationMonoid D := UniqueFactorizationMonoid.strongNormalizationMonoid
    letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid D
    apply (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := F) (hirr.isPrimitive (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mpr hdeg)))).mp
    exact hirr

end

-- Canonical anchors: the Gauss-lemma transport used above, the primitivity of irreducible
-- polynomials, and injectivity of the coefficient map.
#check @Polynomial.IsPrimitive.irreducible_of_irreducible_map_of_injective
#check @Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
#check @Irreducible.isPrimitive
#check @Polynomial.natDegree_pos_iff_degree_pos
#check @IsFractionRing.injective
