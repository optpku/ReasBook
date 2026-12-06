/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_14_1_Laurent

/-!
# Definition 16.14.2: formal Laurent series as coefficient sequences

A formal Laurent series is a doubly infinite sequence `{aᵢ}` over `i : ℤ` with `aᵢ = 0` for all
`i < m` for some integer `m`. Addition and multiplication are the usual convolution formulas
(7.2) and (7.3), now with indices ranging over all integers; although (7.3) is an infinite sum,
only finitely many terms are nonzero. The carrier is mathlib's `LaurentSeries R = HahnSeries ℤ R`,
the coefficient condition is `LaurentSeries.VanishingBelow`, and `LaurentSeries.ofCoeff` constructs
a series from such a sequence. The definitions of this item are already owned by mathlib and by the
foundation module `Ch16.Definition_16_14_1_Laurent`, so this file records them as a labeled check
block.
-/

open scoped LaurentSeries HahnSeries

@[expose] public section

namespace LaurentSeries

universe u

/- Definition 16.14.2: the formal Laurent series `R⸨X⸩` are carried by `LaurentSeries R`, i.e.
`HahnSeries ℤ R`; the source's restriction that `aᵢ = 0` for all `i < m` is `VanishingBelow`
(characterized by `vanishingBelow_iff_exists`), and `ofCoeff` with `ofCoeff_coeff` gives the
series with a prescribed coefficient sequence. Formula (7.2) is `HahnSeries.coeff_add`
(coefficientwise addition), and formula (7.3) is `HahnSeries.coeff_mul`, whose antidiagonal is
taken over the well-ordered supports of `x` and `y`, so it is a finite sum and only finitely many
terms of the formal convolution are nonzero. -/
#check LaurentSeries
#check @VanishingBelow
#check @vanishingBelow_iff_exists
#check @ofCoeff
#check @ofCoeff_coeff
#check @HahnSeries.coeff_add
#check @HahnSeries.coeff_mul
#check (inferInstance : CommRing (LaurentSeries ℤ))

end LaurentSeries

end
