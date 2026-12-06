/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17.Algorithm_17_2_1
theorem euclidean_gcd_algorithm {F : Type*} [Field F] [DecidableEq F] :
    ∃ (code : Program) (C : ℕ), 0 < C ∧
      ∀ g h : F[X], g ≠ 0 → h.degree ≤ g.degree →
        ∃ out : Output F, polynomialOutput out ((EuclideanDomain.gcd g h * Polynomial.C (EuclideanDomain.gcd g h).leadingCoeff⁻¹)) ∧
          ComputesWithWorkspace code (polynomialInput [] [g,h]) out
            (C*(g.natDegree+1)*(h.natDegree+1)) (C*(g.natDegree+h.natDegree+2)) := by sorry
end ANTLocal.Ch17.Algorithm_17_2_1
