/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_6_2

/-! PDF page 560. The preliminary B2 estimate is O(r ell² len(q)). -/
@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.Berlekamp

namespace EdFComplexity

theorem quickDirtyTotalCost_isBigO :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r → F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree → ValidBasis f g →
          RandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f :: List.ofFn g)) (CompleteFactorization f)
            (C*max 1 r*f.natDegree^2*max 1 (Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) := crude_b2_expected_cost


/-- The bound includes one unit per random draw. -/
theorem quickDirtyTotalCost_isBigO_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r → F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree → ValidBasis f g →
          CountedRandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f :: List.ofFn g)) (CompleteFactorization f)
            (C*max 1 r*f.natDegree^2*max 1 (Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2):= by sorry
end EdFComplexity
