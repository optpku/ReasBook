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

namespace ANTLocal.Ch18.Exercise_18_5_2
theorem expected_five_halves_minpoly {F : Type*} [Field F] [Fintype F] :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ f a : F[X], f.Monic → 0 < f.natDegree → a.degree < f.degree →
        RandomFieldRAM.LasVegasWithin code (polynomialInput [] [f,a])
          (fun out ↦ out.naturals=[] ∧
            out.fields=polynomialCoefficients (minpoly F (AdjoinRoot.mk f a)))
          (C*f.natDegree^2*(Nat.sqrt f.natDegree+1))
          (C*f.natDegree*(Nat.sqrt f.natDegree+1)) := by sorry
end ANTLocal.Ch18.Exercise_18_5_2
