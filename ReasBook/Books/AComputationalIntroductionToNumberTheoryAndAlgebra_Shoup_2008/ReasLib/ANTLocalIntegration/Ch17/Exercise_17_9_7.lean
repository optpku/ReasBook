/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17.Fast
theorem multiplication_from_squaring {R : Type*} [CommRing R] [Nontrivial R]
    (h2 : IsUnit (2:R)) (S : ℕ → ℝ) (hS : ANTLocal.IntRAM.WellBehaved S)
    (hsq : SquaringBound R S) :
    ∃ (code : FieldRAM.Program) (C : ℝ), 0 < C ∧
      ∀ (l : ℕ) (g h : R[X]), 0 < l → g.natDegree+1 ≤ l → h.natDegree+1 ≤ l →
        ∃ out : FieldRAM.Output R, polynomialOutput out (g*h) ∧
          OperationsWithin code (polynomialInput [] [g,h]) out (C*S l) := by sorry
end ANTLocal.Ch17.Fast
