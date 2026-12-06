/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Theorem 16.13.1: unit criterion for formal power series

Source (Shoup, §16.8.1). Let `g = ∑ i, aᵢ Xⁱ ∈ R⟦X⟧`. Then `g` is a unit of `R⟦X⟧`
if and only if its constant coefficient `a₀` is a unit of `R`.

Mathlib owns this criterion as `PowerSeries.isUnit_iff_constantCoeff`. The source's
coefficient-sequence presentation `g = ∑ i, aᵢ Xⁱ` is `PowerSeries.mk a`, and
`constantCoeff (PowerSeries.mk a) = a 0` by `PowerSeries.constantCoeff_mk` (`rfl`),
so the canonical form is exactly the source form.
-/

open scoped PowerSeries

variable {R : Type u} [Ring R]

/-
Theorem 16.13.1: for `g = ∑ i, aᵢ Xⁱ = PowerSeries.mk a ∈ R⟦X⟧`, `g` is a unit
of `R⟦X⟧` if and only if `a 0` is a unit of `R`. Since
`constantCoeff (PowerSeries.mk a) = a 0` definitionally, this is precisely
mathlib's canonical `IsUnit φ ↔ IsUnit (constantCoeff φ)`.
-/
#check (PowerSeries.isUnit_iff_constantCoeff :
    ∀ {φ : PowerSeries R}, IsUnit φ ↔ IsUnit (PowerSeries.constantCoeff φ))
