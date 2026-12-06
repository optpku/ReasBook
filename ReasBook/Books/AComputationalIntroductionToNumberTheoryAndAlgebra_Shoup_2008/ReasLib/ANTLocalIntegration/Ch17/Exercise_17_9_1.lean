/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch17.Fast
def OperationsWithin {R : Type*} [CommRing R] (code : FieldRAM.Program)
    (input : FieldRAM.Input R) (out : FieldRAM.Output R) (bound : ℝ) : Prop :=
  ∃ fuel ops space, FieldRAM.Executes code input out fuel ops space ∧ (ops:ℝ) ≤ bound
def MultiplicationBound (R : Type*) [CommRing R] (M : ℕ → ℝ) : Prop :=
  ∃ code : FieldRAM.Program, ∀ (l : ℕ) (g h : R[X]), 0 < l →
    g.natDegree+1 ≤ l → h.natDegree+1 ≤ l →
      ∃ out : FieldRAM.Output R, polynomialOutput out (g*h) ∧
        OperationsWithin code (polynomialInput [] [g,h]) out (M l)
def SquaringBound (R : Type*) [CommRing R] (S : ℕ → ℝ) : Prop :=
  ∃ code : FieldRAM.Program, ∀ (l : ℕ) (g : R[X]), 0 < l → g.natDegree+1 ≤ l →
    ∃ out : FieldRAM.Output R, polynomialOutput out (g^2) ∧
      OperationsWithin code (polynomialInput [] [g]) out (S l)
theorem karatsuba_polynomial_multiplication {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (code : FieldRAM.Program) (C : ℝ), 0 < C ∧
      ∀ (l : ℕ) (g h : R[X]), 0 < l → g.natDegree+1 ≤ l → h.natDegree+1 ≤ l →
        ∃ out : FieldRAM.Output R, polynomialOutput out (g*h) ∧
          OperationsWithin code (polynomialInput [] [g,h]) out
            (C*(l:ℝ)^(Real.log 3/Real.log 2)) := by sorry
end ANTLocal.Ch17.Fast
