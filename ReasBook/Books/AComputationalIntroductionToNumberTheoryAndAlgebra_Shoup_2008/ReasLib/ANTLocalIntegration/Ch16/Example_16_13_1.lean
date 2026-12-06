/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.PowerSeries.PiTopology

public section

/-!
# Example 16.13.1: the inverse of `1 - X` in `R⟦X⟧`

Source (Shoup, §16.8.1). In the ring `R⟦X⟧`, the multiplicative inverse of `1 - X` is the
geometric series `∑_{i=0}^{∞} X^i`.

Translation. Mathlib states the general geometric-series identity
`PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero`: for `f : R⟦X⟧` with
`constantCoeff f = 0` one has `(1 - f) * ∑' i, f ^ i = 1`. The source instance is `f = X`,
whose constant coefficient vanishes. The source treats the series formally; the mathlib
formalization records the convergence of `∑' i, X ^ i` as an explicit `Summable` companion.
-/

open PowerSeries

open PowerSeries.WithPiTopology

open scoped PowerSeries

variable {R : Type u} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]

/-
Example 16.13.1: in the ring `R⟦X⟧`, the multiplicative inverse of `1 - X` is the
geometric series `∑' i : ℕ, X ^ i`. The left-factor identity is the specialization of the
general geometric-series formula to `f = X`, whose constant coefficient vanishes.
-/
#check (PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero
  (PowerSeries.constantCoeff_X (R := R)) :
  (1 - PowerSeries.X : R⟦X⟧) * ∑' i : ℕ, (PowerSeries.X : R⟦X⟧) ^ i = 1)

/-
Example 16.13.1 (2): the right-factor identity `∑' i : ℕ, X ^ i * (1 - X) = 1` holds in
`R⟦X⟧`.
-/
#check (PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
  (PowerSeries.constantCoeff_X (R := R)) :
  (∑' i : ℕ, (PowerSeries.X : R⟦X⟧) ^ i) * (1 - PowerSeries.X : R⟦X⟧) = 1)

/-
Example 16.13.1 (3): the geometric series `∑' i : ℕ, X ^ i` in `R⟦X⟧` is summable.
-/
#check (PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
  (PowerSeries.constantCoeff_X (R := R)) :
  Summable (fun i : ℕ ↦ (PowerSeries.X : R⟦X⟧) ^ i))

public section
namespace ANTLocal.Ch16
open PowerSeries
open scoped PowerSeries

/-- The formal geometric series has coefficient 1 in every degree. Its inverse
identity is algebraic and needs no topology on the coefficient ring. -/
theorem geometricSeries_inverse {R : Type*} [CommRing R] :
    let series := PowerSeries.mk (fun _ : ℕ ↦ (1 : R))
    (1 - PowerSeries.X : R⟦X⟧) * series = 1 ∧
      series * (1 - PowerSeries.X : R⟦X⟧) = 1 := sorry

end ANTLocal.Ch16
end
