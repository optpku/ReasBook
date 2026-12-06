/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Exercise 16.11.3 (printed as Exercise 16.20)

"A computational introduction to number theory and algebra", §16.7 (*Formal derivatives*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 464.


Here `D` is Mathlib's `Polynomial.derivative` and `x` is a root of `g` when `g.IsRoot x`, i.e.
`g.eval x = 0`. Following Exercise 7.18, the root multiplicity `mₓ(g)` is Mathlib's
`g.rootMultiplicity x`, so the statement "`x` is a multiple root of `g`" means
`1 < g.rootMultiplicity x`.

The source side conditions are:

- `hg : g ≠ 0` mirrors the source's finite multiplicity `mₓ(g)` (`rootMultiplicity x 0 = 0` by
  convention);
- `hx : g.IsRoot x` is the source's assertion that `x` is a root of `g`; it is exactly the first
  conjunct of the right-hand side of the criterion.

The item reuses Mathlib's `Polynomial.one_lt_rootMultiplicity_iff_isRoot`, which holds over any
commutative ring without further hypotheses; no integral-domain or characteristic-zero assumption
is needed.
-/

@[expose] public section

universe u

namespace Ch16

open Polynomial

/- Exercise 16.11.3: for `g ∈ R[X]` with `g ≠ 0` and a root `x` of `g`, `x` is a multiple root of
`g` (i.e. `1 < g.rootMultiplicity x`) if and only if `x` is a root of the formal derivative `D(g)`. -/
#check (Polynomial.one_lt_rootMultiplicity_iff_isRoot :
  ∀ {R : Type u} [CommRing R] {g : R[X]} {x : R},
    g ≠ 0 → (1 < g.rootMultiplicity x ↔ g.IsRoot x ∧ (Polynomial.derivative g).IsRoot x))


/-- Multiplicity through divisibility by the square, including the zero
polynomial (Exercise 16.20, PDF p. 464). -/
theorem double_root_iff_derivative_root {R : Type u} [CommRing R] {g : R[X]} {x : R}
    (hx : g.IsRoot x) : ((X - C x) ^ 2 ∣ g) ↔ g.derivative.IsRoot x := sorry

end Ch16
