/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Remark 16.6.1: `F` is a subfield of `F(X)`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 447.


Translation. The rational function field `F(X)` is mathlib's `RatFunc F`. The base field embeds by
the constant map `RatFunc.C : F →+* RatFunc F` with field range `RatFunc.C.fieldRange`, and
`F[X]` sits inside `F(X)` via `algebraMap (Polynomial F) (RatFunc F)`; its image is the range
`(algebraMap (Polynomial F) (RatFunc F)).range`. The fact that `F ⊆ F[X]` is the statement that
`RatFunc.C.fieldRange` lies in that polynomial range, and `RatFunc.C_injective` identifies `F`
with the resulting subfield of `F(X)`.
-/

public section

open Polynomial RatFunc

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 447.


 -/
theorem RatFunc.constants_le_polynomials (F : Type u) [Field F] :
    (RatFunc.C : F →+* RatFunc F).fieldRange ≤ ((algebraMap (Polynomial F) (RatFunc F)).range :
      Set (RatFunc F)) := sorry

/-- Every constant of `F(X)` is the image of a polynomial: `RatFunc.C a` lies in the range of
`algebraMap (Polynomial F) (RatFunc F)`, i.e. in the image of `Polynomial.C a`. -/
theorem RatFunc.C_mem_polynomial_range (F : Type u) [Field F] (a : F) :
    RatFunc.C a ∈ (algebraMap (Polynomial F) (RatFunc F)).range := sorry
