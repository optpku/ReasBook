/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2Support
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Factorization

@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch20.Berlekamp

/-- Crude source analysis preceding Theorem20.11. A uniform finite program
uses O(r ell² len q) expected field operations; input basis occupies O(ell²). -/
theorem crude_b2_expected_cost :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0<C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r→F[X]),
        f.Monic → Squarefree f → 0<f.natDegree → ValidBasis f g →
          RandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f::List.ofFn g)) (CompleteFactorization f)
            (C*max 1 r*f.natDegree^2*max 1 (Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) := by
  refine ⟨ANTLocal.Ch20.Berlekamp.B2Machine.b2Tape, 1024, by decide, ?_⟩
  intro F _ _ r f g hm hs hp hb
  exact (ANTLocal.Ch20.Berlekamp.B2Machine.b2Tape_correct r f g hm hs hp hb).1

/-- Includes the source charge of one field operation per random draw. -/
theorem crude_b2_expected_cost_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0<C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r→F[X]),
        f.Monic → Squarefree f → 0<f.natDegree → ValidBasis f g →
          CountedRandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f::List.ofFn g)) (CompleteFactorization f)
            (C*max 1 r*f.natDegree^2*max 1 (Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) := by
  refine ⟨ANTLocal.Ch20.Berlekamp.B2Machine.b2Tape, 1024, by decide, ?_⟩
  intro F _ _ r f g hm hs hp hb
  exact (ANTLocal.Ch20.Berlekamp.B2Machine.b2Tape_correct r f g hm hs hp hb)

end ANTLocal.Ch20.Berlekamp
end
