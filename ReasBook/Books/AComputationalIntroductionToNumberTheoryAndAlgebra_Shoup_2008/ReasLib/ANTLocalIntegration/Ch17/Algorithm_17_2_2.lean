/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17.Algorithm_17_2_2
theorem extended_euclidean_algorithm {F : Type*} [Field F] [DecidableEq F] :
    ∃ (code : Program) (C : ℕ), 0 < C ∧
      ∀ g h : F[X], g ≠ 0 → h.degree ≤ g.degree →
        ∃ (out : Output F) (d s t : F[X]),
          d = (EuclideanDomain.gcd g h * Polynomial.C (EuclideanDomain.gcd g h).leadingCoeff⁻¹) ∧ g*s+h*t=d ∧
          out.naturals = [d.natDegree+1,s.natDegree+1,t.natDegree+1] ∧
          out.fields = polynomialCoefficients d ++ polynomialCoefficients s ++ polynomialCoefficients t ∧
          ComputesWithWorkspace code (polynomialInput [] [g,h]) out
            (C*(g.natDegree+1)*(h.natDegree+1)) (C*(g.natDegree+h.natDegree+2)) := by sorry
end ANTLocal.Ch17.Algorithm_17_2_2
