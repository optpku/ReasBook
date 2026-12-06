/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Remark 16.18.1

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 483.


See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 483.



This remark is qualitative chapter-opening prose: it asserts no proposition, hypothesizes no object,
and proves no identity. Its mathematical content is the *ambient carrier and instance style* that
the whole chapter adopts, at two layers of coefficients:

- the general layer, where coefficients lie in an arbitrary ring `R`: the carrier is `Polynomial R`
  with `R[X]` arithmetic performed coefficientwise through `Polynomial.coeff` / `Polynomial.C` /
  `Polynomial.X`, and the chapter's "substitute a value" step is `Polynomial.eval`. The
  division-with-remainder algorithm at this layer needs only a coefficient ring and a *monic*
  divisor, and holds through `Polynomial.divByMonic` / `Polynomial.modByMonic_add_div`.
- the specialization, where the coefficient ring is a field `F`: `Polynomial F` is then a
  `EuclideanDomain`, so the full Euclidean division/`gcd` machinery of §17 applies with no
  monicity side condition.

The `#check`/`example` block below records these canonical owners rather than introducing a new
carrier, predicate, or package, which would carry no mathematical content.
-/

public section

universe u

/- Remark 16.18.1: canonical reuse of `Polynomial R` arithmetic, evaluation, and monic division
for an arbitrary coefficient ring `R`, and of `EuclideanDomain (Polynomial F)` for a coefficient
field `F`. -/
#check @Polynomial
#check @Polynomial.coeff
#check @Polynomial.C
#check @Polynomial.X
#check @Polynomial.eval

-- The general layer: coefficientwise `Polynomial R` arithmetic and monic division.
noncomputable example (R : Type u) [CommRing R] : CommRing (Polynomial R) := inferInstance
noncomputable example (R : Type u) [CommRing R] (p h : Polynomial R) : p %ₘ h + h * (p /ₘ h) = p :=
  Polynomial.modByMonic_add_div p h

-- The specialization to a field `F`: `F[X]` is a Euclidean domain.
noncomputable example (F : Type u) [Field F] : EuclideanDomain (Polynomial F) := inferInstance

end
