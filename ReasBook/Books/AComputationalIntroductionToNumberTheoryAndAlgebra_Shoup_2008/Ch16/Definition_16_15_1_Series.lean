/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Reversed Laurent series (Definition 16.15.1)

A reversed Laurent series over `R` is a doubly indexed sequence `{aᵢ}_{i ∈ ℤ}` that vanishes for all
`i` above some bound `m`, written `∑_{i ≤ m} aᵢ Xⁱ`: infinitely many negative powers are allowed,
only finitely many positive ones. This is exactly mathlib's `LaurentSeries R = HahnSeries ℤ R`,
whose supports are automatically bounded below, i.e. nonzero coefficients occur only finitely far to
the right.

This module owns the reversed-series vocabulary: the carrier `ReversedLaurentSeries.Series`, the
bounded-support predicate `IsReversedCoeff` (the source's "`aᵢ = 0` for all `i > m`"), the
construction `ofFunction` of a reversed series from a concrete coefficient function, and the
coefficient bridges for addition (7.2) and multiplication (7.3).
-/

open scoped LaurentSeries HahnSeries

@[expose] public section

namespace ReversedLaurentSeries

universe u

/-- The reversed Laurent series ring `R((X⁻¹))` over `R`: a formal Laurent series in which only
finitely many positive powers of `X` occur, represented as a Hahn series over `ℤ`. Its ring
structure is the canonical `HahnSeries` structure on `R⟦ℤ⟧`. -/
abbrev Series (R : Type u) [Zero R] : Type u := LaurentSeries R

/-- The source's support condition for a reversed Laurent series: the coefficient function
`a : ℤ → R` vanishes above some integer, i.e. `a i = 0` for all `i > m` for some `m`.
Equivalently, `ofFunction a` is a well-defined reversed Laurent series. -/
def IsReversedCoeff {R : Type u} [Zero R] (a : ℤ → R) : Prop :=
  BddAbove (Function.support a)

/-- Companion of `IsReversedCoeff`: a coefficient function is reversed exactly when its support is
bounded above. -/
theorem isReversedCoeff_iff {R : Type u} [Zero R] (a : ℤ → R) :
    IsReversedCoeff a ↔ BddAbove (Function.support a) :=
  sorry

/-- Companion of `IsReversedCoeff`, in the source's own formulation: `a` is a reversed coefficient
sequence iff there is an integer `m` such that `a i = 0` for every `i > m`. -/
theorem isReversedCoeff_iff_exists {R : Type u} [Zero R] (a : ℤ → R) :
    IsReversedCoeff a ↔ ∃ m : ℤ, ∀ i : ℤ, m < i → a i = 0 :=
  sorry

/-- Index reversal `i ↦ -i` turns a reversed coefficient function (nonzero coefficients confined to
`i ≤ m`) into a coefficient function supported above `-m`, i.e. into a Hahn series over `ℤ`. -/
theorem bddBelow_neg_comp {R : Type u} [Zero R] {a : ℤ → R}
    (h : BddAbove (Function.support a)) :
    BddBelow (Function.support fun i => a (-i)) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨-m, fun i hi => ?_⟩
  have hmem : -i ∈ Function.support a := by
    rw [Function.mem_support]
    exact fun hz => hi (by simp [hz])
  have := hm hmem
  omega

/-- The reversed Laurent series `∑_{i ≤ m} aᵢ Xⁱ` with coefficients `a`: the series with coefficient
function `i ↦ a (-i)`, a Hahn series because `a` vanishes above the bound `m`. -/
noncomputable def ofFunction {R : Type u} [Zero R] (a : ℤ → R)
    (h : BddAbove (Function.support a)) : Series R :=
  HahnSeries.ofSuppBddBelow (fun i => a (-i)) (bddBelow_neg_comp h)

/-- Defining formula companion of `ofFunction`: the coefficient of `Xⁱ` in the reversed series with
coefficients `a` is `a i`. -/
theorem coeff_ofFunction {R : Type u} [Zero R] {a : ℤ → R}
    {h : BddAbove (Function.support a)} (i : ℤ) :
    HahnSeries.coeff (ofFunction a h) (-i) = a i :=
  sorry

/-- Extensionality for `ofFunction`: coefficient functions with equal values (and bounded support)
give equal reversed Laurent series. -/
theorem ofFunction_congr {R : Type u} [Zero R] {a b : ℤ → R}
    {ha : BddAbove (Function.support a)} {hb : BddAbove (Function.support b)}
    (hab : ∀ i : ℤ, a i = b i) : ofFunction a ha = ofFunction b hb :=
  sorry

/-- The zero reversed Laurent series is the canonical zero `0` of `HahnSeries ℤ R`, i.e. the series
with coefficient function `0` and bounded (empty) support. -/
theorem ofFunction_zero {R : Type u} [Zero R] {h : BddAbove (Function.support (0 : ℤ → R))} :
    ofFunction (0 : ℤ → R) h = 0 :=
  sorry

/-- Formula (7.2) on raw Hahn indices. The displayed exponent is the negative of the index. -/
theorem coeff_add {R : Type u} [NonUnitalNonAssocRing R] {x y : Series R} (i : ℤ) :
    HahnSeries.coeff (x + y) i = HahnSeries.coeff x i + HahnSeries.coeff y i :=
  sorry

/-- The support of the coefficientwise sum `i ↦ a i + b i` of two bounded-support coefficient
functions is again bounded above. -/
theorem bddAbove_add {R : Type u} [AddZeroClass R] {a b : ℤ → R}
    (ha : BddAbove (Function.support a)) (hb : BddAbove (Function.support b)) :
    BddAbove (Function.support fun i => a i + b i) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  refine ⟨max m n, fun i hi => ?_⟩
  have I : i ≤ max m n := by
    by_contra hlt
    simp only [Function.mem_support] at hi
    have hai : a i = 0 := by
      by_contra hne
      exact hlt (by have := hm (Function.mem_support.mpr hne); omega)
    have hbi : b i = 0 := by
      by_contra hne
      exact hlt (by have := hn (Function.mem_support.mpr hne); omega)
    exact hi (by rw [hai, hbi, add_zero])
  exact I

/-- Addition of reversed Laurent series at the coefficient-function level: the series with
coefficients `i ↦ a i + b i` is the sum of the series with coefficients `a` and `b`. -/
theorem ofFunction_add {R : Type u} [NonUnitalNonAssocRing R] {a b : ℤ → R}
    {ha : BddAbove (Function.support a)} {hb : BddAbove (Function.support b)} :
    ofFunction (fun i => a i + b i) (bddAbove_add ha hb) =
      ofFunction a ha + ofFunction b hb :=
  sorry

/-- Formula (7.3) on raw Hahn indices. For displayed exponent i, take the raw index −i. -/
theorem coeff_mul_eq_finset_sum {R : Type u} [CommSemiring R] (x y : Series R) (i : ℤ) :
    HahnSeries.coeff (x * y) i =
      ∑ jk ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support i,
        HahnSeries.coeff x jk.fst * HahnSeries.coeff y jk.snd :=
  sorry

/-- At displayed exponent i, use the finite antidiagonal at raw index −i.
The raw pair (j,k) represents displayed exponents (−j,−k), whose sum is i. -/
theorem coeff_mul_ofFunction {R : Type u} [CommSemiring R] {a b : ℤ → R}
    {ha : BddAbove (Function.support a)} {hb : BddAbove (Function.support b)} (i : ℤ) :
    HahnSeries.coeff (ofFunction a ha * ofFunction b hb) (-i) =
      ∑ jk ∈ Finset.antidiagonal (ofFunction a ha).isPWO_support
          (ofFunction b hb).isPWO_support (-i), a (-jk.fst) * b (-jk.snd) := sorry

/-- Every upper-bounded displayed coefficient sequence determines a unique
series, and every such series is recovered by these displayed coefficients. -/
theorem existsUnique_ofReversedCoeff {R : Type u} [Zero R] (a : ℤ → R)
    (h : IsReversedCoeff a) :
    ∃! g : Series R, ∀ i : ℤ, g.coeff (-i) = a i := sorry

end ReversedLaurentSeries

end
