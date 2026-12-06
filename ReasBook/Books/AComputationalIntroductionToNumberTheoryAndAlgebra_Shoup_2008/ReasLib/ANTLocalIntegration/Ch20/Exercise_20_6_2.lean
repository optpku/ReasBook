/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_6_1
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Berlekamp.Exercise_20_6_2
theorem berlekamp_basis_algorithm :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → Squarefree f → 0 < f.natDegree →
        ∃ out : FieldRAM.Output F, BasisOutput f out ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f]) out
            (C*(f.natDegree^3+f.natDegree^2*Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) := by sorry
end ANTLocal.Ch20.Berlekamp.Exercise_20_6_2
