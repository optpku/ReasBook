/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_14_1_Laurent

/-!
# Definition 16.14.1: formal Laurent series

The ring `R⸨X⸩` of formal Laurent series consists of formal expressions
`g = ∑_{i=m}^{∞} aᵢ Xⁱ`, where `m` may be any integer and only finitely many negative powers have
nonzero coefficients. This is mathlib's `LaurentSeries R = HahnSeries ℤ R`; the source's
coefficient restriction is `LaurentSeries.VanishingBelow`, and `LaurentSeries.ofCoeff` constructs a
series from a concrete coefficient function.
-/

open scoped LaurentSeries HahnSeries

@[expose] public section

namespace LaurentSeries

universe u

/-- Definition 16.14.1: a coefficient function `a : ℤ → R` is the coefficient sequence of a formal
Laurent series `∑_{i=m}^{∞} aᵢ Xⁱ` precisely when, for some integer `m`, all coefficients `aᵢ` with
`i < m` vanish. -/
theorem coeff_vanishingBelow_iff_exists_laurentSeries {R : Type u} [Zero R] (a : ℤ → R) :
    (∃ m : ℤ, ∀ i : ℤ, i < m → a i = 0) ↔
      ∃ g : LaurentSeries R, ∀ i : ℤ, g.coeff i = a i :=
  sorry

/-- Definition 16.14.1 (2): only finitely many negative powers of `X` occur exactly when the
coefficient function vanishes below some integer `m`. -/
theorem vanishingBelow_iff_finite_negative_support {R : Type u} [Zero R] (a : ℤ → R) :
    (∃ m : ℤ, ∀ i : ℤ, i < m → a i = 0) ↔ Set.Finite {i : ℤ | i < 0 ∧ a i ≠ 0} :=
  sorry

/- Definition 16.14.1: canonical carrier, coefficient condition, construction, and ring structure.
`R⸨X⸩` is `LaurentSeries R`; `VanishingBelow` is the coefficient condition, with
`vanishingBelow_iff_exists` giving the explicit integer bound; `ofCoeff` constructs a series from a
coefficient function vanishing below an integer, and `ofCoeff_coeff` recovers its coefficients. -/
#check LaurentSeries
#check @VanishingBelow
#check @vanishingBelow_iff_exists
#check @ofCoeff
#check @ofCoeff_coeff
#check (inferInstance : CommRing (LaurentSeries ℤ))

end LaurentSeries

end
