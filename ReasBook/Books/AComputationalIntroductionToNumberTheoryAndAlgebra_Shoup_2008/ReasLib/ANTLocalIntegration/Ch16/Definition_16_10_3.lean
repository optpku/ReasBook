/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Definition 16.10.3: algebraic and transcendental elements, and algebraic extensions

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 459.





Mathlib owns the foundational notions: `IsAlgebraic F α` for "`α` is algebraic over `F`",
`Transcendental F α` for "`α` is transcendental over `F`", `minpoly F α` for the
minimal polynomial (§16.5), and `Algebra.IsAlgebraic F E` for "all elements of `E` are
algebraic over `F`". The declarations below expose the source's degree of an element over `F`,
together with the bridges back to that canonical API.

The finite/infinite extension dichotomy and the degree of an extension belong to
Definition 16.10.2 and are not restated here.
-/

@[expose] public section

universe u

namespace Ch16.Algebra

open Polynomial

/-- **Definition 16.10.3 (1)**: let `E` be an extension field of `F` and `α ∈ E`. The degree of
`α` over `F` is the degree `natDegree (minpoly F α)` of its minimal
polynomial over `F` (§16.5). The function is total: for a transcendental element the minimal
polynomial is `0`, so the degree is `0`. -/
noncomputable def degreeOver (F : Type u) {E : Type u} [Field F] [CommRing E] [Algebra F E]
    (α : E) : ℕ :=
  (minpoly F α).natDegree

/-- The degree of `α` over `F` is the natural degree of its minimal polynomial over `F`. -/
theorem degreeOver_def {F E : Type u} [Field F] [CommRing E] [Algebra F E] (α : E) :
    degreeOver F α = (minpoly F α).natDegree :=
  sorry

/-- An element algebraic over `F` has positive degree over `F`. -/
theorem degreeOver_pos {F E : Type u} [Field F] [CommRing E] [Nontrivial E] [Algebra F E] {α : E}
    (h : IsAlgebraic F α) :
    0 < degreeOver F α :=
  sorry

/-- An element is algebraic over `F` exactly when its degree over `F` is positive. -/
theorem algebraic_iff_degreeOver_pos {F E : Type u} [Field F] [CommRing E] [Nontrivial E] [Algebra F E]
    {α : E} :
    IsAlgebraic F α ↔ 0 < degreeOver F α :=
  sorry

/-- A transcendental element has degree `0` over `F`. -/
theorem degreeOver_eq_zero_of_transcendental {F E : Type u} [Field F] [CommRing E]
    [Algebra F E] {α : E} (h : Transcendental F α) :
    degreeOver F α = 0 :=
  sorry

/-! **Definition 16.10.3 (1)**: an element `α ∈ E` is algebraic over `F` exactly when some
non-zero `g ∈ F[X]` satisfies `g(α) = 0`; `Transcendental` is its negation. **Definition
16.10.3 (2)**: `E` is an algebraic extension of `F` exactly when every element of `E` is
algebraic over `F`. Both notions are mathlib owners cited directly. -/

#check @IsAlgebraic
#check @Transcendental
#check @Algebra.isAlgebraic_def

end Ch16.Algebra

end
