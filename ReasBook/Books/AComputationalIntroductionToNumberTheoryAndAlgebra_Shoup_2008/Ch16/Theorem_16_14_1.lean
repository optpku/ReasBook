/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_14_1_Laurent

/-!
# Formal Laurent series over an integral domain

Source Theorem 16.28: if `D` is an integral domain, then the formal Laurent series ring
`D⸨X⸩` is an integral domain. With `D⸨X⸩` represented as mathlib's `LaurentSeries D`, the
canonical owner is the project instance `LaurentSeries.isDomain` (defined in
`Ch16/Definition_16_14_1_Laurent.lean`), which requires `[CommRing D] [IsDomain D]`.
-/

open scoped LaurentSeries HahnSeries

/- Theorem 16.14.1 (source Theorem 16.28). If `D` is an integral domain, then the formal
Laurent series ring `D⸨X⸩` (that is, `LaurentSeries D`) is an integral domain. The canonical
owner is the project instance `LaurentSeries.isDomain`, displayed below. -/
#check @LaurentSeries.isDomain
