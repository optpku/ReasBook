/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.LaurentSeries
@[expose] public section
open Polynomial
namespace ANTLocal.Ch16.Reversed
abbrev Series (R : Type*) [Zero R] := LaurentSeries R
/-- The carrier uses the variable T=X⁻¹. Thus source exponent i is underlying exponent -i. -/
def coeff {R : Type*} [Zero R] (g : Series R) (i : ℤ) : R := g.coeff (-i)
noncomputable def degree {R : Type*} [Zero R] (g : Series R) : WithBot ℤ := by
  classical
  exact if g = 0 then ⊥ else ((-g.order : ℤ) : WithBot ℤ)
noncomputable def leadingCoeff {R : Type*} [Zero R] (g : Series R) : R :=
  HahnSeries.leadingCoeff g
noncomputable def polynomialMap (R : Type*) [CommRing R] : R[X] →+* Series R :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1) 1)
theorem degree_characterization {R : Type*} [Zero R] (g : Series R) (m : ℤ) :
    degree g = m ↔ coeff g m ≠ 0 ∧ ∀ i : ℤ, m < i → coeff g i = 0 := by sorry
theorem leadingCoeff_at_degree {R : Type*} [Zero R] (g : Series R) (hg : g ≠ 0) :
    leadingCoeff g = coeff g (-g.order) := by sorry

theorem degree_zero_and_leadingCoeff_zero {R : Type*} [CommRing R] :
    degree (0 : Series R) = ⊥ ∧ leadingCoeff (0 : Series R) = 0 := sorry

/-- The reversed-series degree and leading coefficient restrict to the ordinary
polynomial operations under the actual polynomial embedding (PDF p. 467). -/
theorem polynomialMap_degree_leadingCoeff {R : Type*} [CommRing R] (f : R[X]) :
    degree (polynomialMap R f) = WithBot.map Int.ofNat f.degree ∧
      leadingCoeff (polynomialMap R f) = f.leadingCoeff := sorry

end ANTLocal.Ch16.Reversed
