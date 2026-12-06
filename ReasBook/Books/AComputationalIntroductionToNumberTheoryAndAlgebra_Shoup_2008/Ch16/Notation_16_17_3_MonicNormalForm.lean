/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Monic normal form of a polynomial over a field

For a polynomial `p` over a field `K`, `Polynomial.monicNormalForm p` is the scalar multiple
`C p.leadingCoeff⁻¹ * p`, the unique monic associate of `p` (for nonzero `p`). This is the monic
normal form used when passing between a unique factorization domain and its fraction field.
-/

open Polynomial

/-- The monic normal form of `p : K[X]`: the concrete scalar multiple `C p.leadingCoeff⁻¹ * p`. -/
public noncomputable def Polynomial.monicNormalForm {K : Type u} [Field K] (p : K[X]) : K[X] :=
  C p.leadingCoeff⁻¹ * p

/-- Computation rule for `Polynomial.monicNormalForm`. -/
public theorem Polynomial.monicNormalForm_apply {K : Type u} [Field K] (p : K[X]) :
    monicNormalForm p = C p.leadingCoeff⁻¹ * p := by
  delta Polynomial.monicNormalForm
  rfl

/-- The monic normal form of a nonzero polynomial is monic. -/
public theorem Polynomial.monicNormalForm_monic {K : Type u} [Field K] (p : K[X]) (hp : p ≠ 0) :
    Monic (monicNormalForm p) :=
  sorry

/-- The monic normal form of a nonzero polynomial is associated to the original polynomial. -/
public theorem Polynomial.monicNormalForm_associated {K : Type u} [Field K] (p : K[X])
    (hp : p ≠ 0) : Associated (monicNormalForm p) p :=
  sorry

/-- A nonzero monic polynomial is its own monic normal form. -/
public theorem Polynomial.monicNormalForm_eq_self_of_monic {K : Type u} [Field K] (p : K[X])
    (hp : p.Monic) : monicNormalForm p = p :=
  sorry

/-- Monic normal form is invariant under multiplication by a nonzero scalar. -/
public theorem Polynomial.monicNormalForm_smul {K : Type u} [Field K] (a : K) (ha : a ≠ 0)
    (p : K[X]) : monicNormalForm (C a * p) = monicNormalForm p :=
  sorry

/-- Monic normal form preserves the natural degree of a nonzero polynomial. -/
public theorem Polynomial.monicNormalForm_natDegree {K : Type u} [Field K] (p : K[X])
    (hp : p ≠ 0) : (monicNormalForm p).natDegree = p.natDegree :=
  sorry
