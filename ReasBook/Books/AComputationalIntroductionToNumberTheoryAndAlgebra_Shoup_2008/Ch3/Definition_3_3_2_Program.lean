/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_1_RAM

/-!
# Programs as finite sequences of RAM instructions

The source's §3.2 "Machine models and complexity theory" defines a *program* to be "a finite
sequence of instructions `I₀, I₁, …`, where each instruction is of one of the following types":
an arithmetic instruction `γ ← α ? β`, a branching instruction `IF α ▷ β GOTO i`, or the `HALT`
instruction. The
instruction *types* are already owned by the inductive `Machine.Instr` of the reusable foundation
module `Ch3.Remark_3_3_1_RAM` (constructors `Instr.arithmetic`, `Instr.branch`, `Instr.halt`), so
they are reused rather than re-declared.

What the source fixes here, beyond the instruction types, is the *program itself*: a first-class
finite sequence of instructions, indexed `I₀, I₁, …`. That object has no standalone owner yet —
the RAM stores its program as the two loose fields `program : ℕ → Instr` and `programLen : ℕ`. This
module introduces the reusable owner:

- `Machine.Program`, the observable data `instrs : ℕ → Instr` together with the length `length`,
  whose instruction `Iᵢ` is `P.instrs i`;
- `Machine.Program.IsFinite`, the source's finiteness condition (all indices at or beyond the length
  hold `halt`), mirroring `Machine.RAM.IsProgram`;
- the companion `def` `Machine.Program.ofInstrs`, the accessors `Machine.Program.get` /
  `Machine.Program.getD`, and the RAM bridge `Machine.Program.ofRAM`.

The instruction sequence and the length are deterministic non-`Prop` data and depend on no proof
obligation; only the `Prop`-valued finiteness companions are deferred to the proof stage. No
instance is declared or registered for `Program`.
-/

public section

namespace Machine

/-- The source's *program*: a finite sequence of instructions, numbered `I₀, I₁, …`. The
observable data is the instruction sequence `instrs : ℕ → Instr` together with the length `length`;
finiteness
is not a field but the separate `Prop`-valued predicate `Program.IsFinite`, so no data hides behind
a proof. The representation mirrors the RAM's own program fields so that the RAM bridge is a direct
projection. -/
structure Program where
  /-- The program's instructions, numbered `I₀, I₁, …`. -/
  instrs : ℕ → Instr
  /-- The number of instructions in the finite program. -/
  length : ℕ

/-- The source's finiteness condition on a program: the program consists of the finite sequence
`I₀, …, I_{length - 1}` of instructions, so every instruction index at or beyond `length` holds
the `halt` instruction. This mirrors the RAM's `Machine.RAM.IsProgram`. -/
def Program.IsFinite (P : Program) : Prop :=
  ∀ i : ℕ, P.length ≤ i → P.instrs i = Instr.halt

/-- The standard constructor for a program from its source data: an instruction sequence `f`
together with its length `n`. This is the visible meaningful `def` that builds the structure from
real data; it registers no instance. -/
def Program.ofInstrs (f : ℕ → Instr) (n : ℕ) : Program :=
  ⟨f, n⟩

/-- The source's instruction `Iᵢ` of a program: the instruction at index `i`, i.e. the observable
lookup `P.instrs i`. -/
def Program.get (P : Program) (i : ℕ) : Instr :=
  P.instrs i

/-- The index-safe instruction lookup of a program: `P.getD i` is the source's instruction `Iᵢ`,
reading any index at or beyond the program length as the `halt` instruction. -/
def Program.getD (P : Program) (i : ℕ) : Instr :=
  if P.length ≤ i then Instr.halt else P.instrs i

/-- The program stored by a RAM, read as a `Program`: this is the bridge connecting the
machine owner `Machine.RAM` of Definition 3.3.1 to the program owner of Definition 3.3.2, taking the
RAM's `program` and `programLen` fields. -/
def Program.ofRAM (M : RAM) : Program :=
  ⟨M.program, M.programLen⟩

/-- The finiteness condition of a program is its unfolding: `P.IsFinite` holds iff every index at or
beyond `P.length` holds `halt`. This is the `_iff` normal form of the definition. -/
theorem Program.isFinite_iff (P : Program) :
    P.IsFinite ↔ ∀ i : ℕ, P.length ≤ i → P.instrs i = Instr.halt :=
  sorry

/-- The finiteness condition on a program entails that instruction `Iᵢ` is `halt` whenever
`P.length ≤ i`; this is the usable form of `Program.IsFinite`, mirroring
`Machine.RAM.program_eq_halt_of_programLen_le`. -/
theorem Program.get_eq_halt_of_length_le (P : Program) (h : P.IsFinite) {i : ℕ}
    (hi : P.length ≤ i) : P.instrs i = Instr.halt :=
  sorry

/-- Transport of finiteness across the RAM bridge: the program of a RAM that satisfies
`RAM.IsProgram` is a finite `Program`. This carries the Definition 3.3.1 finiteness condition onto
`Program.ofRAM`. -/
theorem Program.ofRAM_isFinite (M : RAM) (h : RAM.IsProgram M) : (Program.ofRAM M).IsFinite :=
  sorry

end Machine
