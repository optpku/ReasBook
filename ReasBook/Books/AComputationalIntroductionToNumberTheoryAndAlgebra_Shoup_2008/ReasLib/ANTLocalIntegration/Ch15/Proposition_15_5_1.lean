/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.QuadraticSieve
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SEDL
/-! The source explicitly says “heuristically”: relation density is an
unproved hypothesis, while the interval smoothness lower bound below is a
mathematical statement. The source JSON cuts off the displayed formula;
the complete −1/4 exponent is restored from the book. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.QSDensity
open ANTLocal.QuadraticSieve ANTLocal.SEDL ANTLocal.SmoothRelations
def quadratic_values_density_heuristic (Y Z : ℕ → ℕ) : Prop := RelationDensityHeuristic Y Z
theorem interval_density_lower (Y : ℕ → ℕ)
    (hY : ANTLocal.SEDL.SubexponentialParameter Y (1/2)) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n : ℕ, N≤n →
      Real.exp ((-(1/4:ℝ)-ε)*(Real.log n/Real.log (Y n))*Real.log (Real.log n)) ≤
        heuristicDensity n (Y n) ∧
        heuristicDensity n (Y n) ≤
          Real.exp ((-(1/4:ℝ)+ε)*(Real.log n/Real.log (Y n))*Real.log (Real.log n)) := by sorry
end ANTLocal.Ch15.QSDensity
