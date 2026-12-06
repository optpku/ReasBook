/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality ANTLocal.RandomPrime
/-- The finite-fuel RP procedure samples candidates then runs MR until acceptance. -/
noncomputable abbrev randomPrimeProcedure := rpFuel
/-- Fair bits implement the stated normalized output law, with genuine binary I/O. -/
theorem random_prime_procedure_realizable :
    ∃ P : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ, ∀ m k : ℕ,
      2 ≤ m → 1 ≤ k →
      ANTLocal.RandomIntRAM.ExpectedWithin P [(m:ℤ),(k:ℤ)] (rangeOutput m)
        ⊤ C d ∧ HasOutputLaw P [(m:ℤ),(k:ℤ)] (rpMass m k) := by sorry
end ANT.Ch10
