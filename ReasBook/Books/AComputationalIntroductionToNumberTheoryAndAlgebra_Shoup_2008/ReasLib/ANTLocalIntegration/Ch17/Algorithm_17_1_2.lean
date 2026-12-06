/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_1_1_DivisionExecution
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17
theorem polynomial_division_algorithm {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (code : Program) (C : ℕ), 0 < C ∧
      ∀ g h : R[X], h ≠ 0 → IsUnit h.leadingCoeff →
        ∃ (out : Output R) (q r : R[X]),
          out.naturals = [q.natDegree+1,r.natDegree+1] ∧
          out.fields = polynomialCoefficients q ++ polynomialCoefficients r ∧
          g = h*q+r ∧ r.degree < h.degree ∧
          ComputesWithWorkspace code (polynomialInput [] [g,h]) out
            (C*(h.natDegree+1)*(q.natDegree+1))
            (C*(g.natDegree+h.natDegree+2)) := by
  exact ⟨UnitDivisionMachine.divisionCode, 5, by decide,
    fun g h _ unit => UnitDivisionMachine.division_has_source_workspace g h unit⟩
end ANTLocal.Ch17
