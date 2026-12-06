/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Remark 16.18.2

"A computational introduction to number theory and algebra", §16.17 (*Polynomial arithmetic and
applications*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 483.



This remark is qualitative discussion prose: it asserts no proposition, hypothesizes no object, and
proves no identity. Its mathematical content is that the *same* arithmetic algorithms (division with
remainder, the Euclidean/`mod` algorithm, greatest common divisors, and the extended gcd) run over
several carriers at once, and it is made precise by identifying the common algebraic owner:

- `EuclideanDomain R` is the canonical owner of "an integer-like arithmetic": a division `/` with
  remainder `%`, a well-founded size function, and `gcd`/`lcm` driven by `%`. The `ℤ` ↔ `F[X]`
  similarity "running deeper" is exactly that `ℤ` is a Euclidean domain and, for a field `F`, the
  polynomial ring `F[X]` is again a Euclidean domain, so the identical `gcd`/`%` algorithms apply
  verbatim to both. (This is false for a general `R[X]` over a mere commutative ring, so that case
  is stated only at the general coefficient-arithmetic level below.)
- `ℤ` ↔ `R[X]` at the more general level: for an arbitrary coefficient ring `R`, the polynomial
  ring `Polynomial R` carries commutative-ring (indeed `CommSemiring`) arithmetic performed
  coefficientwise on the coefficient vector `Polynomial.coeff`; this is the "abstract data type"
  that the §17.1 arithmetic algorithms manipulate. The polynomial ring is not a Euclidean domain
  unless the coefficients form a field.

The `#check`/`example` block below records these canonical owners rather than introducing any
carrier or predicate "encoding similarity", which would carry no mathematical content.
-/

public section

universe u

/- Remark 16.18.2: the shared `EuclideanDomain` owner of "integer-like" arithmetic behind the
`ℤ` ↔ `F[X]` analogy — division with remainder and the greatest common divisor — together with the
two carriers exhibiting it, and with general coefficientwise polynomial-ring arithmetic behind the
`ℤ` ↔ `R[X]` analogy.
-/

#check (EuclideanDomain.div_add_mod :
  ∀ {R : Type u} [EuclideanDomain R] (a b : R), b * (a / b) + a % b = a)
#check (@EuclideanDomain.gcd :
  ∀ {R : Type u} [EuclideanDomain R] [DecidableEq R], R → R → R)

-- The integers `ℤ` and, over a field `F`, the polynomial ring `F[X]` are both Euclidean domains:
-- the identical division/`gcd`/`%` algorithm runs on each, formalizing the remark's "deeper"
-- `ℤ` ↔ `F[X]` similarity.
noncomputable example : EuclideanDomain ℤ := inferInstance
noncomputable example (F : Type u) [Field F] : EuclideanDomain (Polynomial F) := inferInstance

-- The general `ℤ` ↔ `R[X]` similarity: `Polynomial R` is a commutative ring for any coefficient
-- ring `R`, with coefficientwise arithmetic; this is the ambient structure of §17.1 algorithms.
noncomputable example (R : Type u) [CommRing R] : CommRing (Polynomial R) := inferInstance

end
