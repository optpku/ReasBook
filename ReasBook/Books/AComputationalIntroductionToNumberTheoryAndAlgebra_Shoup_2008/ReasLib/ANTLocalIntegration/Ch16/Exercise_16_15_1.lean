/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_15_2
@[expose] public section
namespace ANTLocal.Ch16.Reversed
theorem inverse_coefficient_recurrence {R : Type*} [CommRing R]
    (g : Series R) (hg : g ≠ 0) (u : Rˣ) (hu : (u : R) = leadingCoeff g) :
    ∃ h : Series R, g * h = 1 ∧ h * g = 1 ∧
      coeff h g.order = ((u⁻¹ : Rˣ) : R) ∧
      ∀ n : ℕ, 0 < n →
        coeff h (g.order - (n : ℤ)) =
          -((u⁻¹ : Rˣ) : R) *
            ∑ i ∈ Finset.Icc 1 n,
              coeff g (-g.order - (i : ℤ)) *
                coeff h (g.order - ((n - i : ℕ) : ℤ)) := by sorry
end ANTLocal.Ch16.Reversed
