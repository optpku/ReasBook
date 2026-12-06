/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Remark_15_3_2_Modification
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFCosets

/-!
# Exercise 15.3.5 (foundation): the shifted tested value `rep(α² δ)`

Shoup, §15.3 *An algorithm for factoring integers*. Every relation (15.7) has the form
`αᵢ ^ 2 * δ = π₁ ^ eᵢ₁ ⋯ π_k ^ eᵢ_k` with a single shared `δ ∈ Zₙ*`. The value tested for
`y`-smoothness in the sampling procedure is `rep(αᵢ² δ) = ((αᵢ : ZMod n) ^ 2 * (δ : ZMod n)).val`,
a natural number; it is `y`-smooth when its prime factors are at most `y`.
-/

public section

namespace Ch15

/-- The source's success event for the attempt `(α, δ)`: `rep(α² δ)` is `y`-smooth. -/
def shiftedSmooth {n : ℕ} (y : ℕ) (α δ : (ZMod n)ˣ) : Prop :=
  AntStatements.Ch15.sourceSEFSmooth y (shiftedSearchValue α δ)

/-- Membership companion for `shiftedSmooth`: `shiftedSmooth` is `y`-smoothness of
`shiftedSearchValue`. -/
theorem shiftedSmooth_iff {n : ℕ} (y : ℕ) (α δ : (ZMod n)ˣ) :
    shiftedSmooth y α δ ↔ AntStatements.Ch15.sourceSEFSmooth y (shiftedSearchValue α δ) := sorry

/-- The shifted value of a unit is nonzero whenever the modulus exceeds `1`, since `α ^ 2 * δ` is a
unit. -/
theorem shiftedSearchValue_ne_zero {n : ℕ} (hn : 1 < n) (α δ : (ZMod n)ˣ) :
    shiftedSearchValue α δ ≠ 0 := sorry

/-- Bridge to `Ch15.searchValue`: with the trivial shift `δ = 1`, the shifted tested value is the
plain search value `rep(α²)` of Exercise 15.3.3. -/
theorem searchValue_eq_shiftedSearchValue_one {n : ℕ} (α : (ZMod n)ˣ) :
    shiftedSearchValue α 1 = searchValue α := sorry

end Ch15

end
