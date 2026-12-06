/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.HahnSeries.Summable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_14_2

/-!
# Theorem 16.14.3: formal Laurent series over a field form a field

Source Theorem 16.30. If `F` is a field, then `F⸨X⸩` is a field. The carrier `F⸨X⸩` is mathlib's
`LaurentSeries F = HahnSeries ℤ F` (Definition 16.14.2), and the field structure is the canonical
Hahn-series field instance `HahnSeries.instField` specialized to the ordered additive value group
`ℤ`.
-/

open LaurentSeries HahnSeries

@[expose] public section

universe u

#check @HahnSeries.instField

-- Theorem 16.14.3: if `F` is a field, then the formal Laurent series `F⸨X⸩` form a field.
noncomputable example (F : Type u) [Field F] : Field F⸨X⸩ := HahnSeries.instField

end
