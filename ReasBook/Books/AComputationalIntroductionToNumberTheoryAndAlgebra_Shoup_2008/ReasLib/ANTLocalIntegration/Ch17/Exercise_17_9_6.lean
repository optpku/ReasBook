/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17.Fast
theorem division_as_fast_as_multiplication {R : Type*} [CommRing R] [Nontrivial R]
    (M : ℕ → ℝ) (hM : ANTLocal.IntRAM.WellBehaved M) (hmul : MultiplicationBound R M) :
    ∃ (code : FieldRAM.Program) (C : ℝ), 0 < C ∧
      ∀ (l : ℕ) (g h : R[X]), 0 < l → g.natDegree+1 ≤ l → h.natDegree+1 ≤ l →
        h ≠ 0 → IsUnit h.leadingCoeff → ∃ (out : FieldRAM.Output R) (q r : R[X]),
          g=h*q+r ∧ r.degree < h.degree ∧
          out.naturals=[q.natDegree+1,r.natDegree+1] ∧
          out.fields=polynomialCoefficients q ++ polynomialCoefficients r ∧
          OperationsWithin code (polynomialInput [l] [g,h]) out (C*M l) := by sorry
end ANTLocal.Ch17.Fast
