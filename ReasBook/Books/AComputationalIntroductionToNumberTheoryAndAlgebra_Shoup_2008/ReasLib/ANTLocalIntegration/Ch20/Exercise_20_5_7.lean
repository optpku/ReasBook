/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.AgendaBand
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20
theorem fast_equal_degree_factorization :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          RandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k)
            (C*(Nat.size k*f.natDegree^2*(Nat.sqrt f.natDegree+1)+
              f.natDegree^2*Nat.size (Fintype.card F)))
            (C*f.natDegree*(Nat.sqrt f.natDegree+1)) := by
  obtain ⟨C,hC,all⟩ := FastFactor.equal_degree_public_bounds FastFactor.Agenda.program _ FastFactor.Agenda.uniform_band
  exact ⟨FastFactor.Agenda.program,C,hC,fun F _ _ _ f k valid => (all F f k valid).2.1⟩

/-- Includes the source charge of one field operation per random draw. -/
theorem fast_equal_degree_factorization_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [k,Fintype.card F] [f])
            (EqualDegreeOutput f k)
            (C*(Nat.size k*f.natDegree^2*(Nat.sqrt f.natDegree+1)+
              f.natDegree^2*Nat.size (Fintype.card F)))
            (C*f.natDegree*(Nat.sqrt f.natDegree+1)) := by
  obtain ⟨C,hC,all⟩ := FastFactor.equal_degree_public_bounds FastFactor.Agenda.program _ FastFactor.Agenda.uniform_band
  exact ⟨FastFactor.Agenda.program,C,hC,fun F _ _ _ f k valid => (all F f k valid).1⟩
end ANTLocal.Ch20
