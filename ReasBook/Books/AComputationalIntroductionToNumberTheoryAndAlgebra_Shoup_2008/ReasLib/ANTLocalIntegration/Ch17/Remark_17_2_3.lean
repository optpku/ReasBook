/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.Ideal.Span
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

namespace ANTLocal.Ch17
theorem bezout_and_generated_ideal {F : Type*} [Field F] [DecidableEq F] (g h : F[X]) :
    (∃ s t : F[X], g*s+h*t = (EuclideanDomain.gcd g h * Polynomial.C (EuclideanDomain.gcd g h).leadingCoeff⁻¹)) ∧
      Ideal.span ({g,h} : Set F[X]) = Ideal.span ({(EuclideanDomain.gcd g h * Polynomial.C (EuclideanDomain.gcd g h).leadingCoeff⁻¹)} : Set F[X]) := by sorry
end ANTLocal.Ch17
