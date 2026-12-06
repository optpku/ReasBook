/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ENat.Defs

/-!
# Multiplicity of a point as a root of a polynomial

For `g ∈ R[X]` and `x ∈ R`, this module extends mathlib's `ℕ`-valued
`Polynomial.rootMultiplicity x g` to a `WithTop ℕ`-valued multiplicity which takes the value
`⊤` at the zero polynomial, as required by the source convention `m_x(0) := ∞`.

The finite branch is mathlib's largest power of `X - C x` dividing `g`; the zero branch is an
explicit definitional case, and the specification lemmas below expose both branches.
-/

public section

universe u

open Polynomial

namespace Ch7

variable {R : Type u} [CommRing R]

/-- The exponent `m_x(g)` giving the multiplicity of `x` as a root of `g`: it is `∞` for the
zero polynomial and the finite mathlib value `Polynomial.rootMultiplicity x g` otherwise. -/
noncomputable def rootMultiplicity (x : R) (g : R[X]) : WithTop ℕ :=
  letI := Classical.decEq R
  if _ : g = 0 then ⊤ else ↑(Polynomial.rootMultiplicity x g)


/-- For a nonzero polynomial, the extended multiplicity is the finite mathlib multiplicity. -/
theorem rootMultiplicity_eq_coe_of_ne_zero {x : R} {g : R[X]} (hg : g ≠ 0) :
    Ch7.rootMultiplicity x g = ↑(Polynomial.rootMultiplicity x g) :=
  sorry

/-- The extended multiplicity of the zero polynomial is `∞`. -/
theorem rootMultiplicity_eq_top_of_eq_zero {x : R} {g : R[X]} (hg : g = 0) :
    Ch7.rootMultiplicity x g = ⊤ :=
  sorry

/-- A polynomial not having `x` as a root has extended multiplicity zero, provided it is
nonzero. -/
theorem rootMultiplicity_eq_zero_of_not_isRoot {x : R} {g : R[X]} (hg : g ≠ 0)
    (hx : ¬ Polynomial.IsRoot g x) :
    Ch7.rootMultiplicity x g = 0 :=
  sorry

/-- The extended multiplicity vanishes exactly for nonzero polynomials not having `x` as a
root. -/
theorem rootMultiplicity_zero_iff (x : R) (g : R[X]) :
    Ch7.rootMultiplicity x g = 0 ↔ g ≠ 0 ∧ ¬ Polynomial.IsRoot g x :=
  sorry

/-- The extended multiplicity equals one exactly for nonzero polynomials whose mathlib
multiplicity at `x` equals one. -/
theorem rootMultiplicity_eq_one_iff (x : R) (g : R[X]) :
    Ch7.rootMultiplicity x g = 1 ↔ g ≠ 0 ∧ Polynomial.rootMultiplicity x g = 1 :=
  sorry

/-- The linear factor `X - x` has extended multiplicity one at `x`. -/
theorem rootMultiplicity_X_sub_C_self [Nontrivial R] {x : R} :
    Ch7.rootMultiplicity x (X - C x) = 1 :=
  sorry

/-- A nonzero constant polynomial has extended multiplicity zero at any point. -/
theorem rootMultiplicity_C {c : R} (hc : c ≠ 0) (x : R) :
    Ch7.rootMultiplicity x (C c) = 0 :=
  sorry

end Ch7

end
