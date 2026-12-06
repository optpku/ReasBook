/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.Units

/-!
# Theorem 7.4.1: degree additivity, the domain structure, and the units of `D[X]`

Shoup, §7.2.2 (Basic properties of polynomial rings). The source prose numbers this statement
"Theorem 7.9"; the authoritative label for this item is `Theorem 7.4.1`:

> Let `D` be an integral domain. Then:
> (i) for all `g, h ∈ D[X]`, we have `deg (gh) = deg g + deg h`;
> (ii) `D[X]` is an integral domain;
> (iii) `(D[X])* = D*`.

Throughout, an integral domain is a commutative nontrivial ring without zero divisors, i.e.
`IsDomain D` (Definition 7.2.2), and `D[X]` is `Polynomial D`. The source's degree convention
assigns the zero polynomial degree `-∞`; this is mathlib's `Polynomial.degree : WithBot ℕ`
(`degree 0 = ⊥`), which also makes the additivity in (i) hold for all `g, h` including `0`.

The three clauses are stated atomically. Clause (i) uses `Polynomial.degree`; the ℕ-valued
`natDegree` equality is a companion normal form. Clause (iii) says that the units of `D[X]` are
exactly the constant polynomials whose constant term is a unit of `D`; the degree-zero
formulation and the constant-polynomial formulation are both recorded.

The canonical mathlib owners `Polynomial.degree_mul`, `Polynomial.natDegree_mul`,
`Polynomial.instIsDomainOfIsCancelAdd`, `Polynomial.isUnit_iff`, and `Polynomial.isUnit_C` are
checked below for provenance. Proofs are deferred: this is the statement stage.
-/

public section

universe u

namespace Ch7

/-- **Theorem 7.4.1 (1)**. Over an integral domain `D`, the degree of a product of polynomials is
the sum of the degrees: for all `g h : D[X]`, `(g * h).degree = g.degree + h.degree`, with the
source's convention `degree 0 = ⊥` for the zero polynomial (so the identity holds also when `g` or
`h` vanishes). -/
theorem thm_7_4_1_degree_mul {D : Type u} [CommRing D] [IsDomain D]
    (g h : Polynomial D) : (g * h).degree = g.degree + h.degree :=
  sorry

/-- Companion to Theorem 7.4.1 (1). The `ℕ`-valued form of degree additivity over an integral
domain for nonzero `g h : D[X]`: `(g * h).natDegree = g.natDegree + h.natDegree`. The hypothesis
`hg : g ≠ 0` and `hh : h ≠ 0` are necessary because `natDegree 0 = 0`; the zero-polynomial case is
covered by the `WithBot ℕ` statement `thm_7_4_1_degree_mul`. -/
theorem thm_7_4_1_natDegree_mul {D : Type u} [CommRing D] [IsDomain D]
    {g h : Polynomial D} (hg : g ≠ 0) (hh : h ≠ 0) :
    (g * h).natDegree = g.natDegree + h.natDegree :=
  sorry

/-- **Theorem 7.4.1 (2)**. If `D` is an integral domain, then the polynomial ring `D[X]` is an
integral domain. This exposes mathlib's global instance `Polynomial.instIsDomainOfIsCancelAdd`
as a source-facing fact; no new instance is declared. -/
theorem polynomial_isDomain_of_isDomain {D : Type u} [CommRing D] [IsDomain D] :
    IsDomain (Polynomial D) :=
  sorry

/-- **Theorem 7.4.1 (3)**. The units of `D[X]` over an integral domain `D` are exactly the
polynomials of degree zero: `IsUnit p ↔ p.degree = 0` for `p : D[X]`. Since the non-zero elements
of `D` are exactly the degree-zero polynomials of `D[X]`, this is the source's `(D[X])* = D*`. -/
theorem polynomial_isUnit_iff_degree_eq_zero {D : Type u} [CommRing D] [IsDomain D]
    (p : Polynomial D) : IsUnit p ↔ p.degree = 0 ∧ IsUnit p.leadingCoeff :=
  sorry

/-- Companion to Theorem 7.4.1 (3), in the constant-polynomial form: `p : D[X]` is a unit if and
only if it is `C r` for a unit `r` of `D`. This is the canonical-owner specification
`Polynomial.isUnit_iff`, bridged with `Polynomial.isUnit_C`; it makes `(D[X])* = D*` explicit as a
statement about constants. -/
theorem polynomial_isUnit_iff_exists_const {D : Type u} [CommRing D] [IsDomain D]
    (p : Polynomial D) : IsUnit p ↔ ∃ r : D, IsUnit r ∧ p = Polynomial.C r :=
  sorry

end Ch7

/- Theorem 7.4.1. Canonical mathlib owners of the three clauses, checked for provenance. -/
#check @Polynomial.degree_mul
#check @Polynomial.natDegree_mul
#check @Polynomial.instIsDomainOfIsCancelAdd
#check @Polynomial.isUnit_iff
#check @Polynomial.isUnit_C

end
