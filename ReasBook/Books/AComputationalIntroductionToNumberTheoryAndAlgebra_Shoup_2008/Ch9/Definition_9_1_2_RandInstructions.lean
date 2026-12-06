/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_1_1_RandomBit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_3_2_Program

/-!
# Random-bit instructions and program-level randomness (§9.1)

The source's §9.1 introduces, on top of the deterministic idealized RAM of §3.2, a new
instruction type `γ ← RAND`: executing it assigns to the destination `γ` a bit sampled uniformly
from `{0, 1}` independently of the execution of every other random-bit instruction (Definition
9.1.1, owned by `Ch9.Definition_9_1_1_RandomBit`).

This module owns the reusable primitive layer for that extension:

* `Machine.RandInstr`, the source's instruction language for a *randomized* RAM — the deterministic
  instructions of `Machine.Instr` of §3.2, unchanged, together with the new `γ ← RAND` instruction,
  whose destination `γ` has the same shape `m[a]`/`m[m[a]]` as an arithmetic destination;
* `Machine.RandInstr.arity`, the signature of an instruction, giving the number of distinct
  execution outcomes it has: `0` for `HALT`, `1` for a deterministic instruction, and `2` for
  `γ ← RAND` (the two possible bits);
* `Machine.RandInstr.Runs`, a witnessed execution of a randomness-aware program;
* the predicates `UsesRandomBit` / `UsesNoRandomBit` on an instruction stream, recording whether
  the program uses at least one random-bit instruction or none at all (Definition 9.1.2);
* the bridge `RandomBitInstruction.executionPath` between the Definition 9.1.1 owner of the
  random-bit instruction and a concrete execution path.

The instruction set, signatures and execution paths are concrete data; only the specification
`Prop`s are deferred.
-/

@[expose] public section

universe u

namespace Machine

/-- The instruction set of the source's randomized random access machine: the deterministic
instructions `arithmetic`, `branch`, and `halt` of §3.2, and the new random-bit instruction
`γ ← RAND` of §9.1. The destination `γ` of `γ ← RAND` is stored as `(a, indirect)`, meaning the
cell `m[a]` (when `indirect = false`) or the indirect cell `m[m[a]]` (when `indirect = true`),
exactly as for the destination of an arithmetic instruction. -/
inductive RandInstr where
  /-- A deterministic instruction `γ ← α ? β`, `IF α ▷ β GOTO i`, or `HALT` of §3.2. -/
  | basic (i : Instr)
  /-- The random-bit instruction `γ ← RAND`: the source's "new type of instruction", assigning a
  uniformly random bit to the destination cell `m[a]` or `m[m[a]]`. -/
  | rand (a : ℕ) (indirect : Bool)

/-- The signature of a randomness-aware instruction: the number of distinct outcomes of executing
it. `HALT` has no continuation (`0`), a deterministic instruction has exactly one outcome (`1`),
and `γ ← RAND` has the two outcomes corresponding to the drawn bit (`2`). -/
def RandInstr.arity : RandInstr → ℕ
  | .basic (.arithmetic _ _ _ _ _) => 1
  | .basic (.branch _ _ _ _) => 1
  | .basic .halt => 0
  | .rand _ _ => 2

/-- Signature of a deterministic arithmetic instruction: one outcome. -/
theorem RandInstr.arity_basic_arithmetic (op : ArithOp) (α β : Operand) (a : ℕ)
    (indirect : Bool) : (RandInstr.basic (.arithmetic op α β a indirect)).arity = 1 := sorry

/-- Signature of a deterministic branching instruction: one outcome. -/
theorem RandInstr.arity_basic_branch (cmp : Cmp) (α β : Operand) (target : ℕ) :
    (RandInstr.basic (.branch cmp α β target)).arity = 1 := sorry

/-- Signature of `HALT`: no outcome. -/
theorem RandInstr.arity_basic_halt : (RandInstr.basic .halt).arity = 0 := sorry

/-- Signature of `γ ← RAND`: exactly two outcomes, the two possible bits. -/
theorem RandInstr.arity_rand (a : ℕ) (indirect : Bool) : (RandInstr.rand a indirect).arity = 2 :=
  sorry

/-- A witnessed execution of a randomness-aware program: either the program has halted (no
outcome), or the current instruction `I` has been executed with outcome `x : Fin I.arity` and is
followed by `r : Runs`. The outcome of a deterministic instruction is forced, while that of
`γ ← RAND` is the drawn bit. -/
inductive RandInstr.Runs where
  /-- The program has reached a `HALT` instruction. -/
  | nil
  /-- An executed instruction `I` with its outcome `x`, followed by the rest of the execution. -/
  | cons {I : RandInstr} (x : Fin (RandInstr.arity I)) (r : Runs)

/-- The instruction stored at a given index of a randomness-aware program. -/
def RandInstr.at (prog : ℕ → RandInstr) (i : ℕ) : RandInstr :=
  prog i

/-- Companion unfolding of `RandInstr.at`: the indexed instruction is the program applied at that
index. -/
theorem RandInstr.at_def (prog : ℕ → RandInstr) (i : ℕ) : RandInstr.at prog i = prog i :=
  rfl

/-- The program of a RAM read as a randomness-aware program, without any random-bit instruction:
the bridge from the §3.2 machine `Machine.RAM` to `RandInstr`. -/
def RandInstr.ofRAM (M : RAM) : ℕ → RandInstr :=
  fun i ↦ RandInstr.basic (M.program i)

/-- A program of the deterministic instruction language (§3.2) read as a randomness-aware
instruction stream. -/
def RandInstr.ofInstrs (prog : ℕ → Instr) : ℕ → RandInstr :=
  fun i ↦ RandInstr.basic (prog i)

end Machine

namespace ProbabilisticAlgorithm

/-! ## Program-level randomness (Definition 9.1.2) -/

/-- An instruction stream uses a random-bit instruction when some instruction of the stream is
the source's `γ ← RAND`. This is the source's "use random-bit instructions" for a randomized
random access machine. -/
def UsesRandomBit (prog : ℕ → Machine.RandInstr) : Prop :=
  ∃ i : ℕ, ∃ a : ℕ, ∃ indirect : Bool, prog i = Machine.RandInstr.rand a indirect

/-- An instruction stream uses no random-bit instruction when none of its instructions is
`γ ← RAND`. This is the source's "do not use random-bit instructions". -/
def UsesNoRandomBit (prog : ℕ → Machine.RandInstr) : Prop :=
  ∀ i : ℕ, ∀ a : ℕ, ∀ indirect : Bool, prog i ≠ Machine.RandInstr.rand a indirect

/-- Normal form of `UsesRandomBit`: some indexed instruction of the stream is `γ ← RAND`. -/
theorem usesRandomBit_iff (prog : ℕ → Machine.RandInstr) :
    UsesRandomBit prog ↔
      ∃ i : ℕ, ∃ a : ℕ, ∃ indirect : Bool, prog i = Machine.RandInstr.rand a indirect := sorry

/-- Normal form of `UsesNoRandomBit`: no indexed instruction of the stream is `γ ← RAND`. -/
theorem usesNoRandomBit_iff (prog : ℕ → Machine.RandInstr) :
    UsesNoRandomBit prog ↔
      ∀ i : ℕ, ∀ a : ℕ, ∀ indirect : Bool, prog i ≠ Machine.RandInstr.rand a indirect := sorry

/-- A finite program of §3.2, read as a randomness-aware instruction stream, uses no random-bit
instruction. -/
theorem usesNoRandomBit_ofInstrs (prog : ℕ → Machine.Instr) :
    UsesNoRandomBit (Machine.RandInstr.ofInstrs prog) := sorry

/-- Construction of a probabilistic instruction stream from a source random-bit instruction: a
stream that executes the Definition 9.1.1 instruction at index `0`. -/
theorem usesRandomBit_ofRand (a : ℕ) (indirect : Bool) :
    UsesRandomBit
      (fun i ↦ if i = 0 then Machine.RandInstr.rand a indirect
        else Machine.RandInstr.basic .halt) :=
  sorry

/-- A stream built from a deterministic §3.2 instruction stream uses no random-bit instruction. -/
theorem usesNoRandomBit_ofInstrs_iff (prog : ℕ → Machine.Instr) :
    UsesNoRandomBit (Machine.RandInstr.ofInstrs prog) ↔
      ∀ i : ℕ, ∀ a : ℕ, ∀ indirect : Bool,
        Machine.RandInstr.ofInstrs prog i ≠ Machine.RandInstr.rand a indirect := sorry

/-- The execution path of a Definition 9.1.1 random-bit instruction: at the executed step
`R.step ω` the program's instruction is executed, the outcome of `γ ← RAND` being the realized bit
`R.bitAt ω`; every other executed instruction has its single outcome or halts. -/
def RandomBitInstruction.executionPath {Ω : Type u} [MeasurableSpace Ω]
    (R : RandomBitInstruction Ω) (ω : Ω) (prog : ℕ → Machine.RandInstr) :
    Machine.RandInstr.Runs :=
  match prog (R.step ω) with
  | .basic .halt => .nil
  | .basic (.arithmetic _ _ _ _ _) => .nil
  | .basic (.branch _ _ _ _) => .nil
  | .rand a indirect =>
      .cons (I := .rand a indirect)
        ({ val := if R.bitAt ω then 1 else 0
           isLt := by
            split
            · show 1 < (Machine.RandInstr.rand a indirect).arity
              simp [Machine.RandInstr.arity]
            · show 0 < (Machine.RandInstr.rand a indirect).arity
              simp [Machine.RandInstr.arity] } : Fin (Machine.RandInstr.rand a indirect).arity)
        .nil

end ProbabilisticAlgorithm

end
