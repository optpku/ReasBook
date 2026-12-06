/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Exercise 16.14.1: the formal Laurent series over a field are the fraction field of the power
series

Source Exercise 16.24. If `F` is a field, then `F⸨X⸩` is the field of fractions of `F⟦X⟧`: no
proper subfield of `F⸨X⸩` contains `F⟦X⟧`. Here `F⟦X⟧` sits inside `F⸨X⸩` as the image of the
coefficient inclusion `HahnSeries.ofPowerSeries ℤ F`.
-/

open scoped LaurentSeries HahnSeries

@[expose] public section

universe u
namespace LaurentSeries

/-- Exercise 16.14.1: for a field `F`, the Laurent series `F⸨X⸩` form a field of fractions of the
power series `F⟦X⟧`, the inclusion being `algebraMap (PowerSeries F) (LaurentSeries F)`, whose
underlying map is `HahnSeries.ofPowerSeries ℤ F`. -/
theorem isFractionRing_powerSeries (F : Type u) [Field F] :
    IsFractionRing (PowerSeries F) (LaurentSeries F) :=
  sorry

/-- Exercise 16.14.1 (2): no proper subfield of `F⸨X⸩` contains `F⟦X⟧`; every intermediate field
`E` of `F⸨X⸩` containing all embedded power series `algebraMap (PowerSeries F) (LaurentSeries F) f`
is the whole of `F⸨X⸩`. -/
theorem eq_top_of_powerSeries_le (F : Type u) [Field F]
    (E : IntermediateField F (LaurentSeries F))
    (hE : ∀ f : PowerSeries F, algebraMap (PowerSeries F) (LaurentSeries F) f ∈ E) :
    E = ⊤ :=
  sorry

end LaurentSeries

end
