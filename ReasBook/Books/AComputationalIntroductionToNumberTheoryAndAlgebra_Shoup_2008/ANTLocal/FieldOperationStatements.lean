/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Exact execution predicates for source notes that bound field operations
without claiming a storage bound. Charged operations come from real finite
program runs; termination and correct output are separate requirements. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Computation.Statements
def RandomWithin {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F)
    (spec : FieldRAM.Output F → Prop) (bound : ℝ≥0∞) : Prop :=
  (⨆ fuel : ℕ, RandomFieldRAM.doneProbability code input fuel)=1 ∧
    (∀ fuel s, s∈(RandomFieldRAM.run code input fuel).support →
      s.status=.done → spec (FieldRAM.readOutput s)) ∧
    RandomFieldRAM.expectedFieldOps code input≤bound
def DeterministicWithin {F : Type*} [Field F]
    (code : FieldRAM.Program) (input : FieldRAM.Input F)
    (spec : FieldRAM.Output F → Prop) (bound : ℝ) : Prop :=
  ∃ out fuel ops space, FieldRAM.Executes code input out fuel ops space ∧
    spec out ∧ (ops:ℝ)≤bound
end ANTLocal.Computation.Statements
