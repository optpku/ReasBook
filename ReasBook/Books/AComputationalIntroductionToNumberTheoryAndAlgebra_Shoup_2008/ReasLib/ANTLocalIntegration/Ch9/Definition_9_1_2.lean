/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_1_2_RandInstructions
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_1_2_Algorithm

/-!
# Probabilistic and deterministic algorithms (Definition 9.1.2)

The source's §9.1 introduces the random-bit instruction `γ ← RAND` into the idealized random access
machine of §3.2 (Definition 9.1.1) and then classifies the machine's algorithms by the instructions
of their programs:

> Algorithms that use random-bit instructions are called probabilistic (or randomized), while
> those that do not are called deterministic.

The instruction language is owned by `Machine.RandInstr` with the two occurrence predicates
`ProbabilisticAlgorithm.UsesRandomBit` / `UsesNoRandomBit` on instruction streams (module
`Ch9.Definition_9_1_2_RandInstructions`), and the algorithm-level predicates
`RandomizedAlgorithm.IsProbabilistic` / `IsDeterministic` live in
`Ch9.Definition_9_1_2_Algorithm`. This file states the two clauses of the definition.
-/

@[expose] public section

open ProbabilisticAlgorithm

/-- Definition 9.1.2 (1): "Algorithms that use random-bit instructions are called probabilistic
(or randomized)." An algorithm `A` of the randomized RAM is probabilistic exactly when its
program contains some instruction `γ ← RAND`. -/
theorem definition_9_1_2_probabilistic (A : RandomizedAlgorithm) :
    A.IsProbabilistic ↔
      ∃ i : ℕ, ∃ a : ℕ, ∃ indirect : Bool,
        A.program i = Machine.RandInstr.rand a indirect :=
  sorry

/-- Definition 9.1.2 (2): "those that do not [use random-bit instructions] are called
deterministic." An algorithm `A` of the randomized RAM is deterministic exactly when none of its
program's instructions is `γ ← RAND`. -/
theorem definition_9_1_2_deterministic (A : RandomizedAlgorithm) :
    A.IsDeterministic ↔
      ∀ i : ℕ, ∀ a : ℕ, ∀ indirect : Bool,
        A.program i ≠ Machine.RandInstr.rand a indirect :=
  sorry

/-- Definition 9.1.2: the classification of algorithms into probabilistic and deterministic ones
is exhaustive and disjoint, `A.IsDeterministic ↔ ¬ A.IsProbabilistic`. -/
theorem definition_9_1_2_exhaustive (A : RandomizedAlgorithm) :
    A.IsDeterministic ↔ ¬ A.IsProbabilistic :=
  sorry

/-- The instruction stream of a §3.2 RAM is deterministic in the sense of Definition 9.1.2. -/
theorem definition_9_1_2_ram_deterministic (M : Machine.RAM) :
    (RandomizedAlgorithm.ofInstrs M.program).IsDeterministic :=
  sorry

end
