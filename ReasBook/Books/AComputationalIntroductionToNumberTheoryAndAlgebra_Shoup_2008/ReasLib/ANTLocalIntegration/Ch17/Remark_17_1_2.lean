/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.RingTheory.AdjoinRoot
@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch17
theorem residue_ring_arithmetic {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (addCode subCode mulCode : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ f g h : R[X], f ≠ 0 → IsUnit f.leadingCoeff →
        g.degree < f.degree → h.degree < f.degree →
        (∃ (out : FieldRAM.Output R) (p : R[X]), polynomialOutput out p ∧
          p.degree < f.degree ∧ AdjoinRoot.mk f p=AdjoinRoot.mk f g+AdjoinRoot.mk f h ∧
          FieldRAM.ComputesWithWorkspace addCode (polynomialInput [] [f,g,h]) out
            (C*(f.natDegree+1)) (C*(f.natDegree+1))) ∧
        (∃ (out : FieldRAM.Output R) (p : R[X]), polynomialOutput out p ∧
          p.degree < f.degree ∧ AdjoinRoot.mk f p=AdjoinRoot.mk f g-AdjoinRoot.mk f h ∧
          FieldRAM.ComputesWithWorkspace subCode (polynomialInput [] [f,g,h]) out
            (C*(f.natDegree+1)) (C*(f.natDegree+1))) ∧
        (∃ (out : FieldRAM.Output R) (p : R[X]), polynomialOutput out p ∧
          p.degree < f.degree ∧ AdjoinRoot.mk f p=AdjoinRoot.mk f g*AdjoinRoot.mk f h ∧
          FieldRAM.ComputesWithWorkspace mulCode (polynomialInput [] [f,g,h]) out
            (C*(f.natDegree+1)^2) (C*(f.natDegree+1))) := by sorry
end ANTLocal.Ch17
