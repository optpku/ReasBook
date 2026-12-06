/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_1_2_RandInstructions

/-!
# Probabilistic and deterministic algorithms (§9.1)

Definition 9.1.2 of the source classifies the algorithms of a randomized random access machine by
the instructions of their program: "Algorithms that use random-bit instructions are called
probabilistic (or randomized), while those that do not are called deterministic." The occurrence
predicates on an instruction stream are owned by `Ch9.Definition_9_1_2_RandInstructions`; this
module adds the algorithm-level view, an algorithm together with its program.

The algorithm is represented by its instruction stream `program : ℕ → Machine.RandInstr`; the rest
of the algorithm's data (input encoding, running time, output distribution) is not needed to
decide whether it uses `γ ← RAND`, so it is not bundled here. The predicates are `Prop`-valued and
the program is an explicit parameter, since the classification is a property of one fixed program,
not an ambient canonical interface.
-/

@[expose] public section

namespace ProbabilisticAlgorithm

/-- An algorithm of the randomized random access machine, recorded only by its program: the
instruction stream that it executes. -/
structure RandomizedAlgorithm where
  /-- The program of the algorithm, its instructions indexed `I₀, I₁, …`. -/
  program : ℕ → Machine.RandInstr

/-- An algorithm read off a deterministic §3.2 instruction stream: all its instructions are
deterministic, so this is the canonical construction of an algorithm from a RAM program. -/
def RandomizedAlgorithm.ofInstrs (prog : ℕ → Machine.Instr) : RandomizedAlgorithm where
  program := Machine.RandInstr.ofInstrs prog

/-- The source's probabilistic (randomized) algorithms: those that use random-bit instructions,
i.e. whose program contains at least one `γ ← RAND`. -/
def RandomizedAlgorithm.IsProbabilistic (A : RandomizedAlgorithm) : Prop :=
  UsesRandomBit A.program

/-- The source's deterministic algorithms: those that do not use random-bit instructions, i.e.
whose program contains no `γ ← RAND`. This is the §9.1 syntactic notion, distinct from
`ProbabilisticAlgorithm.Algorithm.IsDeterministic` of §9.7.3 (determinism of the output law). -/
def RandomizedAlgorithm.IsDeterministic (A : RandomizedAlgorithm) : Prop :=
  UsesNoRandomBit A.program

/-- Characterization of probabilistic algorithms in terms of their program: `A` is probabilistic
iff some indexed instruction of its program is `γ ← RAND`. -/
theorem RandomizedAlgorithm.isProbabilistic_iff (A : RandomizedAlgorithm) :
    A.IsProbabilistic ↔
      ∃ i : ℕ, ∃ a : ℕ, ∃ indirect : Bool,
        A.program i = Machine.RandInstr.rand a indirect := sorry

/-- Characterization of deterministic algorithms in terms of their program: `A` is
deterministic iff no indexed instruction of its program is `γ ← RAND`. -/
theorem RandomizedAlgorithm.isDeterministic_iff (A : RandomizedAlgorithm) :
    A.IsDeterministic ↔
      ∀ i : ℕ, ∀ a : ℕ, ∀ indirect : Bool,
        A.program i ≠ Machine.RandInstr.rand a indirect := sorry

/-- The classification of Definition 9.1.2 is exhaustive and disjoint: an algorithm is
deterministic iff it is not probabilistic. -/
theorem RandomizedAlgorithm.isDeterministic_iff_not_isProbabilistic
    (A : RandomizedAlgorithm) : A.IsDeterministic ↔ ¬ A.IsProbabilistic := sorry

/-- An algorithm obtained from a deterministic §3.2 program is deterministic. -/
theorem RandomizedAlgorithm.isDeterministic_ofInstrs (prog : ℕ → Machine.Instr) :
    (RandomizedAlgorithm.ofInstrs prog).IsDeterministic := sorry

end ProbabilisticAlgorithm

end
