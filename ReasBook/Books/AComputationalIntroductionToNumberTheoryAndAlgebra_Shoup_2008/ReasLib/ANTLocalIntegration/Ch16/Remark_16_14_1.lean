/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.LaurentSeries

/-!
# Remark 16.14.1: formal power series inside formal Laurent series

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 466.


Translation. With `LaurentSeries R = R⸨X⸩` and `PowerSeries R = R⟦X⟧`, the canonical embedding
`HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →+* R⸨X⸩` carries `R⟦X⟧` onto a subring
`LaurentSeries.powerSeriesSubring R` of `R⸨X⸩`. Since this is an injective ring homomorphism,
`R⟦X⟧` is viewed as a subring of `R⸨X⸩`; the ring-operation laws are already supplied by the
`RingHom` structure of `HahnSeries.ofPowerSeries` and are not restated here.

The subring owner is stated for a commutative coefficient ring `[CommRing R]`, as in the source
(Shoup works over commutative rings here). Mathlib's field-only
`LaurentSeries.Comparison.powerSeries_as_subring` is the same construction specialized to a field.
The ring structure needed for `Subring (R⸨X⸩)` comes from the `HahnSeries` commutative-ring
instance, so `[CommRing R]` is the weakest hypothesis available for this owner.
-/

open scoped PowerSeries HahnSeries LaurentSeries

@[expose] public section

namespace LaurentSeries

universe u

variable (R : Type u) [CommRing R]

/-- The subring `R⟦X⟧ ⊆ R⸨X⸩` given as the image of the canonical embedding
`HahnSeries.ofPowerSeries ℤ R : R⟦X⟧ →+* R⸨X⸩`. This is the general-ring version of the
formal owner of the inclusion of formal power series in formal Laurent series. -/
noncomputable def powerSeriesSubring : Subring (LaurentSeries R) :=
  Subring.map (HahnSeries.ofPowerSeries ℤ R) ⊤

/-- Membership in `powerSeriesSubring R` is exactly being the image of a formal power series. -/
theorem mem_powerSeriesSubring (x : LaurentSeries R) :
    x ∈ powerSeriesSubring R ↔ ∃ f : PowerSeries R, (f : LaurentSeries R) = x :=
  sorry

/-- Every formal power series, seen in `R⸨X⸩`, lies in the subring `powerSeriesSubring R`. -/
theorem coe_powerSeriesSubring (f : PowerSeries R) :
    (f : LaurentSeries R) ∈ powerSeriesSubring R :=
  sorry

/-- The subring `R⟦X⟧ ⊆ R⸨X⸩` is ring-isomorphic to `R⟦X⟧` itself, via the embedding
`HahnSeries.ofPowerSeries ℤ R`. -/
noncomputable def powerSeriesSubringEquiv :
    PowerSeries R ≃+* powerSeriesSubring R :=
  ((Subring.topEquiv).symm).trans
    (Subring.equivMapOfInjective ⊤ (HahnSeries.ofPowerSeries ℤ R)
      HahnSeries.ofPowerSeries_injective)

/-- The ring equivalence `powerSeriesSubringEquiv R`, composed with the inclusion of the
subring, is the canonical embedding `R⟦X⟧ → R⸨X⸩`. -/
theorem coe_powerSeriesSubringEquiv_apply (f : PowerSeries R) :
    ((powerSeriesSubringEquiv R f : powerSeriesSubring R) : LaurentSeries R) =
      (f : LaurentSeries R) :=
  sorry

/-- `Remark 16.14.1`: the canonical map `R⟦X⟧ → R⸨X⸩` is injective, so `R⟦X⟧` is viewed as a
subring of `R⸨X⸩`. -/
theorem powerSeries_coe_injective :
    Function.Injective (fun f : PowerSeries R ↦ (f : LaurentSeries R)) :=
  sorry


/-- The ordinary polynomial subring maps through the power series subring
into Laurent series, with both maps injective (PDF p. 466). -/
theorem polynomial_powerSeries_laurent_inclusions :
    Function.Injective (fun p : Polynomial R ↦ (p : PowerSeries R)) ∧
    Function.Injective (fun p : Polynomial R ↦ ((p : PowerSeries R) : LaurentSeries R)) ∧
    ∀ p : Polynomial R, ((p : PowerSeries R) : LaurentSeries R) ∈ powerSeriesSubring R :=
  sorry

end LaurentSeries
