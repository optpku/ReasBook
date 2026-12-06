/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_15_1_Series

/-!
# Definition 16.15.1: reversed Laurent series

A reversed Laurent series over `R` is a doubly infinite sequence `{aᵢ}_{i ∈ ℤ}` with `aᵢ = 0` for
all `i > m` for some integer `m`, written `∑_{i ≤ m} aᵢ Xⁱ`. Addition and multiplication are the
usual coefficient formulas (7.2) and (7.3), whose product sum is finite.

The carrier `R((X⁻¹))` is the canonical Hahn series type `LaurentSeries R`, and the source's
condition `aᵢ = 0` for `i > m` is `ReversedLaurentSeries.IsReversedCoeff a`, stated verbatim in
`isReversedCoeff_iff_exists`. See `Ch16/Definition_16_15_1_Series.lean` for the
coefficient formulas.
-/

open scoped LaurentSeries

@[expose] public section

/-- **Definition 16.15.1.** A reversed Laurent series over a ring `R` is a doubly infinite sequence
`{aᵢ}_{i ∈ ℤ}` of elements of `R` with the restriction that for some integer `m`, `aᵢ = 0` for every
`i > m`; it is written `g = ∑_{i ≤ m} aᵢ Xⁱ`. The examples are the series themselves, carried by
`R((X⁻¹)) = ReversedLaurentSeries.Series R`, and the vanishing condition is the predicate
`ReversedLaurentSeries.IsReversedCoeff`. -/
theorem definition_16_15_1_reversed_series {R : Type} [Zero R] (a : ℤ → R) :
    ReversedLaurentSeries.IsReversedCoeff a ↔ ∃ m : ℤ, ∀ i : ℤ, m < i → a i = 0 :=
  ReversedLaurentSeries.isReversedCoeff_iff_exists a

/-- The upper-bounded sequence in Definition 16.15.1 denotes an actual series
with these displayed coefficients (PDF pp. 466–467). -/
theorem reversedSeries_from_displayed_coefficients {R : Type*} [Zero R] (a : ℤ → R) :
    (∃ m : ℤ, ∀ i : ℤ, m < i → a i = 0) ↔
      ∃ g : ReversedLaurentSeries.Series R, ∀ i : ℤ, g.coeff (-i) = a i := sorry
