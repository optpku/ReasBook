/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_4_2_Multiplicity

/-!
# Roots, simple roots, and multiple roots

This module gives the source vocabulary for a point `x` and a polynomial `p`: `x` is a root of
`p` of multiplicity `m_x(p)`, a simple root when `m_x(p) = 1`, and a multiple root when
`m_x(p) > 1`. Here `m_x` is the `WithTop ℕ`-valued multiplicity of
`Ch7.Definition_7_4_2_Multiplicity`, taking the value `∞` at the zero polynomial.

Each classification is an ordinary predicate over fixed `p` and `x`, with companion
characterizations in terms of mathlib's `Polynomial.IsRoot` and finite
`Polynomial.rootMultiplicity`.
-/

public section

universe u

open Polynomial

namespace Ch7

variable {R : Type u} [CommRing R]

/-- `x` is a root of `p` of multiplicity `m_x(p)`: the multiplicity is positive, equivalently
`p` is nonzero and `Polynomial.IsRoot p x`. -/
def IsRootOfMultiplicity (p : R[X]) (x : R) : Prop :=
  0 < Ch7.rootMultiplicity x p

/-- `IsRootOfMultiplicity p x` holds exactly when `p` is nonzero and `x` is a root of `p`. -/
theorem isRootOfMultiplicity_iff (p : R[X]) (x : R) :
    IsRootOfMultiplicity p x ↔ Polynomial.IsRoot p x :=
  sorry

/-- `x` is a simple root of `p` when its multiplicity at `x` is one. -/
def IsSimpleRoot (p : R[X]) (x : R) : Prop :=
  Ch7.rootMultiplicity x p = 1

/-- `IsSimpleRoot p x` holds exactly when `p` is nonzero, has `x` as a root, and the finite
mathlib multiplicity at `x` is one. -/
theorem isSimpleRoot_iff (p : R[X]) (x : R) :
    IsSimpleRoot p x ↔
      p ≠ 0 ∧ Polynomial.IsRoot p x ∧ Polynomial.rootMultiplicity x p = 1 :=
  sorry

/-- `x` is a multiple root of `p` when its multiplicity at `x` is greater than one. -/
def IsMultipleRoot (p : R[X]) (x : R) : Prop :=
  1 < Ch7.rootMultiplicity x p

/-- `IsMultipleRoot p x` holds exactly when `p` is nonzero, has `x` as a root, and the finite
mathlib multiplicity at `x` is greater than one. -/
theorem isMultipleRoot_iff (p : R[X]) (x : R) :
    IsMultipleRoot p x ↔
      p = 0 ∨ (p ≠ 0 ∧ Polynomial.IsRoot p x ∧ 1 < Polynomial.rootMultiplicity x p) :=
  sorry

/-- A simple root is a root of positive multiplicity. -/
theorem IsSimpleRoot.isRootOfMultiplicity {p : R[X]} {x : R}
    (h : IsSimpleRoot p x) : IsRootOfMultiplicity p x :=
  sorry

/-- A multiple root is a root of positive multiplicity. -/
theorem IsMultipleRoot.isRootOfMultiplicity {p : R[X]} {x : R}
    (h : IsMultipleRoot p x) : IsRootOfMultiplicity p x :=
  sorry

/-- A root of positive multiplicity is a mathlib root. -/
theorem IsRootOfMultiplicity.isRoot {p : R[X]} {x : R}
    (h : IsRootOfMultiplicity p x) : Polynomial.IsRoot p x :=
  sorry

/-- A simple root is a mathlib root. -/
theorem IsSimpleRoot.isRoot {p : R[X]} {x : R}
    (h : IsSimpleRoot p x) : Polynomial.IsRoot p x :=
  sorry

/-- A multiple root is a mathlib root. -/
theorem IsMultipleRoot.isRoot {p : R[X]} {x : R}
    (h : IsMultipleRoot p x) : Polynomial.IsRoot p x :=
  sorry

end Ch7

end
