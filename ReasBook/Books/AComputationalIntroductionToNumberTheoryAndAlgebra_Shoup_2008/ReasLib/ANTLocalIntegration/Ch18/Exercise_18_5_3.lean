/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_1_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.AdjoinRoot
@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch18.Exercise_18_5_3
theorem deterministic_field_minpoly_algorithms {F : Type*} [Field F] :
    ∃ (linearSpace babyGiant : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ f a : F[X], f.Monic → Irreducible f → 0 < f.natDegree → a.degree < f.degree →
        (∃ out : FieldRAM.Output F,
          out.naturals=[] ∧ out.fields=polynomialCoefficients (minpoly F (AdjoinRoot.mk f a)) ∧
          FieldRAM.ComputesWithWorkspace linearSpace (polynomialInput [] [f,a]) out
            (C*f.natDegree^3) (C*f.natDegree)) ∧
        (∃ out : FieldRAM.Output F,
          out.naturals=[] ∧ out.fields=polynomialCoefficients (minpoly F (AdjoinRoot.mk f a)) ∧
          FieldRAM.ComputesWithWorkspace babyGiant (polynomialInput [] [f,a]) out
            (C*f.natDegree^2*(Nat.sqrt f.natDegree+1))
            (C*f.natDegree*(Nat.sqrt f.natDegree+1))) := by sorry
end ANTLocal.Ch18.Exercise_18_5_3
