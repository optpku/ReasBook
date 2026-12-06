/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.RingTheory.AdjoinRoot
@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch17
theorem modular_composition_algorithms {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (horner babyGiant : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (k : ℕ) (f g a : R[X]), 0 < k → 0 < f.natDegree → IsUnit f.leadingCoeff →
        g.degree < (k : WithBot ℕ) → a.degree < f.degree →
        (∃ (out : FieldRAM.Output R) (p : R[X]), polynomialOutput out p ∧
          p.degree < f.degree ∧ AdjoinRoot.mk f p=aeval (AdjoinRoot.mk f a) g ∧
          FieldRAM.ComputesWithWorkspace horner (polynomialInput [k] [f,g,a]) out
            (C*k*f.natDegree^2) (C*f.natDegree)) ∧
        (∃ (out : FieldRAM.Output R) (p : R[X]), polynomialOutput out p ∧
          p.degree < f.degree ∧ AdjoinRoot.mk f p=aeval (AdjoinRoot.mk f a) g ∧
          FieldRAM.ComputesWithWorkspace babyGiant (polynomialInput [k] [f,g,a]) out
            (C*(k*f.natDegree+(Nat.sqrt k+1)*f.natDegree^2))
            (C*(Nat.sqrt k+1)*f.natDegree)) := by sorry
end ANTLocal.Ch17
