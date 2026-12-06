/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM

@[expose] public section
open scoped ENNReal
namespace AntStatements.Ch9

/-- A real finite program increments j from 1, draws uniformly in 0..j-1,
and stops at the first zero. The mandatory increments force infinite expected
actual time, with almost-sure halting and the exact terminal-j law. -/
theorem increasing_one_hit_loop_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ, 0 < C ∧
      ANTLocal.RandomIntRAM.ExpectedWithin program []
        (fun out => ∃ j : ℕ, 2 ≤ j ∧ out = [(j : ℤ)]) ⊤ C d ∧
      ANTLocal.RandomIntRAM.expectedTime program ANTLocal.RandomIntRAM.noOracles [] = ⊤ ∧
      (∀ j : ℕ, 2 ≤ j →
        ANTLocal.RandomIntRAM.outcomeProbability program ANTLocal.RandomIntRAM.noOracles []
          (fun out => out = [(j : ℤ)]) =
          1 / ((j : ℝ≥0∞) * ((j-1 : ℕ) : ℝ≥0∞))) ∧
      (∀ fuel s, s ∈ (ANTLocal.RandomIntRAM.run program ANTLocal.RandomIntRAM.noOracles [] fuel).support →
        s.status = .done → ∃ j : ℕ, 2 ≤ j ∧
          ANTLocal.IntRAM.outputMatches s.core.memory [(j : ℤ)] ∧ j - 1 ≤ s.time) := by sorry

end AntStatements.Ch9
