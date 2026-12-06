/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Notation_16_15_1
@[expose] public section
namespace ANTLocal.Ch16.Reversed
noncomputable def geometricInverse {R : Type*} [CommRing R] (a : R) : Series R :=
  HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n : ℕ ↦ if n = 0 then 0 else a ^ (n - 1))
theorem geometricInverse_spec {R : Type*} [CommRing R] (a : R) :
    (X R - HahnSeries.C a) * geometricInverse a = 1 ∧
      geometricInverse a * (X R - HahnSeries.C a) = 1 ∧
      ∀ j : ℕ, 0 < j → coeff (geometricInverse a) (-(j : ℤ)) = a ^ (j - 1) := by sorry
end ANTLocal.Ch16.Reversed
