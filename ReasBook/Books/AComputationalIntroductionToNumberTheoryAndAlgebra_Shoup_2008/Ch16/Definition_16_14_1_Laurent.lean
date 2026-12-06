/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.LaurentSeries

/-!
# Formal Laurent series

The formal Laurent series `R⸨X⸩` are represented by mathlib's `LaurentSeries R`, i.e. Hahn series
over `ℤ`. This module records the source's coefficient condition: a doubly indexed coefficient
function `a : ℤ → R` has only finitely many nonzero negative terms exactly when it vanishes below
some integer. It also constructs the corresponding Laurent series from such a function.
-/

open scoped LaurentSeries HahnSeries

@[expose] public section

namespace LaurentSeries

universe u

/-- The coefficient condition for a formal Laurent series: a function `a : ℤ → R` vanishes below
some integer, so only finitely many negative powers of `X` have nonzero coefficients. -/
def VanishingBelow {R : Type u} [Zero R] (a : ℤ → R) : Prop :=
  BddBelow (Function.support a)

/-- Companion of `VanishingBelow`: vanishing below a bound is the same as bounded-below support. -/
theorem vanishingBelow_iff_bddBelow {R : Type u} [Zero R] (a : ℤ → R) :
    VanishingBelow a ↔ BddBelow (Function.support a) :=
  sorry

/-- Companion of `VanishingBelow` in the source's formulation: there is an integer `m` such that
`a i = 0` for every `i < m`. -/
theorem vanishingBelow_iff_exists {R : Type u} [Zero R] (a : ℤ → R) :
    VanishingBelow a ↔ ∃ m : ℤ, ∀ i : ℤ, i < m → a i = 0 :=
  sorry

/-- The formal Laurent series `∑ i, a i X^i` associated to a coefficient function vanishing below
some integer. -/
noncomputable def ofCoeff {R : Type u} [Zero R] (a : ℤ → R) (h : VanishingBelow a) :
    LaurentSeries R :=
  HahnSeries.ofSuppBddBelow a h

/-- Defining property of `ofCoeff`: the coefficient of `X^i` is the supplied coefficient `a i`. -/
theorem ofCoeff_coeff {R : Type u} [Zero R] {a : ℤ → R} {h : VanishingBelow a} (i : ℤ) :
    HahnSeries.coeff (ofCoeff a h) i = a i :=
  sorry

/-- Extensionality for `ofCoeff`: pointwise equal coefficient functions give
equal Laurent series. -/
theorem ofCoeff_congr {R : Type u} [Zero R] {a b : ℤ → R}
    {ha : VanishingBelow a} {hb : VanishingBelow b} (hab : ∀ i : ℤ, a i = b i) :
    ofCoeff a ha = ofCoeff b hb :=
  sorry

/-- Zero normal form: the zero coefficient function gives the zero Laurent series. -/
theorem ofCoeff_zero {R : Type u} [Zero R] {h : VanishingBelow (0 : ℤ → R)} :
    ofCoeff (0 : ℤ → R) h = 0 :=
  sorry

/-- Coefficient formula for addition of formal Laurent series. -/
theorem coeff_add {R : Type u} [NonUnitalNonAssocRing R] {x y : LaurentSeries R} (i : ℤ) :
    HahnSeries.coeff (x + y) i = HahnSeries.coeff x i + HahnSeries.coeff y i :=
  sorry

/-- The coefficientwise sum of two functions vanishing below integers also vanishes below an
integer. -/
theorem vanishingBelow_add {R : Type u} [AddZeroClass R] {a b : ℤ → R}
    (ha : VanishingBelow a) (hb : VanishingBelow b) :
    VanishingBelow fun i => a i + b i :=
  sorry

/-- Addition of formal Laurent series is coefficientwise on their defining coefficient
functions. -/
theorem ofCoeff_add {R : Type u} [NonUnitalNonAssocRing R] {a b : ℤ → R}
    (ha : VanishingBelow a) (hb : VanishingBelow b) :
    ofCoeff (fun i => a i + b i) (vanishingBelow_add ha hb) =
      ofCoeff a ha + ofCoeff b hb :=
  sorry

/-- The formal Laurent series over an integral domain form an integral domain. -/
instance isDomain {R : Type u} [CommRing R] [IsDomain R] : IsDomain (LaurentSeries R) :=
  inferInstanceAs (IsDomain (HahnSeries ℤ R))

end LaurentSeries

end
