/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_15_2
@[expose] public section
namespace ANTLocal.Ch16.Reversed
theorem degree_mul_and_units {R : Type*} [CommRing R] (g h : Series R) :
    degree (g * h) ≤ degree g + degree h ∧
      ((Function.Injective (fun a : R ↦ leadingCoeff g * a) ∨
        Function.Injective (fun a : R ↦ leadingCoeff h * a)) →
        degree (g * h) = degree g + degree h) ∧
      (h ≠ 0 → IsUnit (leadingCoeff h) →
        ∃ u : (Series R)ˣ, (u : Series R) = h ∧
          degree (g * ((u⁻¹ : (Series R)ˣ) : Series R)) =
            degree g + (h.order : WithBot ℤ)) := by sorry
end ANTLocal.Ch16.Reversed
