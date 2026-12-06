/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Exercise_19_3_2_JordanTotient

/-!
# Elements of a given degree in a finite field extension

For a finite extension `E/F` and a natural number `d`, the set `degreeElement F E d`
consists of the elements of `E` whose minimal polynomial over `F` lies among the
polynomials of degree dividing `d`; these are the "low degree" elements, and for
`d = [E : F]` they form the subfield `elementarySubfield F E`. The source's elements
of degree exactly `d` are the set `degreeExactElement F E d`, the union of the root
sets of the monic irreducible polynomials over `F` of degree `d`.
-/

namespace Ch19

open Polynomial

open scoped Polynomial

universe u v

/-- The set of monic irreducible polynomials over `F` whose degree divides `d`. These are
exactly the minimal polynomials of the elements of a finite extension of degree `d`. -/
public def dvdMinimalPolys (F : Type u) [Field F] (d : ℕ) : Set F[X] :=
  {g | g.Monic ∧ Irreducible g ∧ g.natDegree ∣ d}

/-- Membership characterization of `dvdMinimalPolys`. -/
public theorem mem_dvdMinimalPolys {F : Type u} [Field F] {d : ℕ} {g : F[X]} :
    g ∈ dvdMinimalPolys F d ↔ g.Monic ∧ Irreducible g ∧ g.natDegree ∣ d :=
  sorry

/-- The elements of `E` whose minimal polynomial over `F` has degree dividing `d`; this
is the disjoint union of the root sets of the polynomials in `dvdMinimalPolys F d`. -/
public def degreeElement (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E] (d : ℕ) :
    Set E :=
  {x | (minpoly F x).Monic ∧ Irreducible (minpoly F x) ∧ (minpoly F x).natDegree ∣ d}

/-- Membership characterization of `degreeElement`. -/
public theorem mem_degreeElement {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    {d : ℕ} {x : E} :
    x ∈ degreeElement F E d ↔
      (minpoly F x).Monic ∧ Irreducible (minpoly F x) ∧ (minpoly F x).natDegree ∣ d :=
  sorry

/-- Every element of a finite-dimensional extension has integral (hence monic)
minimal polynomial, so `degreeElement F E d` is the set of elements whose degree over `F`
divides `d`. -/
public theorem mem_degreeElement_iff_natDegree_dvd {F : Type u} {E : Type v} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {d : ℕ} {x : E} :
    x ∈ degreeElement F E d ↔ (minpoly F x).natDegree ∣ d :=
  sorry

/-- Exact degree, as opposed to degree dividing the given number. -/
public def degreeExactElement (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
    (d : ℕ) : Set E :=
  {x | (minpoly F x).natDegree = d}

public theorem mem_degreeExactElement {F : Type u} {E : Type v} [Field F] [Field E]
    [Algebra F E] {d : ℕ} {x : E} :
    x ∈ degreeExactElement F E d ↔ (minpoly F x).natDegree = d := Iff.rfl

/-- In a finite extension, exact degree d implies degree dividing d. -/
public theorem degreeExactElement_subset_degreeElement {F : Type u} {E : Type v} [Field F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {d : ℕ} :
    degreeExactElement F E d ⊆ degreeElement F E d := sorry

/-- The subfield of `E` generated over `F` by the elements whose minimal polynomial has
degree dividing `[E : F]`. In a finite extension of degree `ℓ` it is the set of "low
degree" elements `E'` interpolated by the exercise. -/
public def elementarySubfield (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] : IntermediateField F E :=
  IntermediateField.adjoin F (degreeElement F E (Module.finrank F E))

/-- Membership characterization of `elementarySubfield`. -/
public theorem mem_elementarySubfield {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {x : E} :
    x ∈ elementarySubfield F E ↔
      (minpoly F x).Monic ∧ Irreducible (minpoly F x) ∧
        (minpoly F x).natDegree ∣ Module.finrank F E :=
  sorry

/-- The degree of an element divides the degree of the extension exactly when it lies in
the elementary subfield. -/
public theorem degree_le_iff_mem_elementarySubfield {F : Type u} {E : Type v} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {x : E} :
    x ∈ elementarySubfield F E ↔ (minpoly F x).natDegree ∣ Module.finrank F E :=
  sorry

/-- The elements of degree at most `[E : F]` are exactly the elements of the elementary
subfield `elementarySubfield F E`. -/
public theorem degreeElement_eq_elementarySet {F : Type u} {E : Type v} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] :
    degreeElement F E (Module.finrank F E) = (elementarySubfield F E : Set E) :=
  sorry

end Ch19
