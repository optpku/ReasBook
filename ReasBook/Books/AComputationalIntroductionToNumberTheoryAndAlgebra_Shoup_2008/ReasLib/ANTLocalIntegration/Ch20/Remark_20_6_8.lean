/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_6_4

/-! PDF page 560. This sentence introduces the refined expected cost of B2,
printed as Theorem 20.11 immediately after the preliminary estimate. -/
@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch20.Berlekamp

theorem stage_two_refined_bound :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r → F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree → ValidBasis f g →
          RandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f :: List.ofFn g)) (CompleteFactorization f)
            (C*max 1 (Nat.size r)*f.natDegree^2*max 1 (Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) := refined_b2_expected_cost


/-- The bound includes one unit per random draw. -/
theorem stage_two_refined_bound_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r → F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree → ValidBasis f g →
          CountedRandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f :: List.ofFn g)) (CompleteFactorization f)
            (C*max 1 (Nat.size r)*f.natDegree^2*max 1 (Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2):= by sorry
end ANTLocal.Ch20.Berlekamp
