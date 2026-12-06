/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_15_2
@[expose] public section
namespace ANTLocal.Ch16.Reversed
theorem squareRoot_iff_even_degree_and_square_leadingCoeff
    {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (g : Series F) (hg : g ≠ 0) :
    (∃ h : Series F, h ^ 2 = g) ↔
      Even (-g.order) ∧ ∃ a : F, a ^ 2 = leadingCoeff g := by sorry
end ANTLocal.Ch16.Reversed
