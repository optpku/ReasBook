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

namespace ANTLocal.Ch18
theorem power_sequence_minpoly_and_rank {F E : Type*} [Field F] [CommRing E] [Algebra F E]
    (a : E) (ha : minpoly F a ≠ 0) :
    sequenceMinpoly (F := F) (fun i ↦ a^i)=minpoly F a ∧
      LinearIndependent F (fun i : Fin (minpoly F a).natDegree ↦ a^i.val) := by sorry
theorem residue_minpoly_random_algorithm {F : Type*} [Field F] [Fintype F] :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ f a : F[X], f.Monic → 0 < f.natDegree → a.degree < f.degree →
        RandomFieldRAM.LasVegasWithin code (polynomialInput [] [f,a])
          (fun out ↦ out.naturals=[] ∧
            out.fields=polynomialCoefficients (minpoly F (AdjoinRoot.mk f a)))
          (C*f.natDegree^3) (C*f.natDegree^2) := by sorry
end ANTLocal.Ch18
