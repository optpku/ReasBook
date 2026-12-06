/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Basic

/-!
# The idealized random access machine (RAM) of §3.2

The source's §3.2 "Machine models and complexity theory" introduces, so that "our theorems on the
running times of algorithms have a precise mathematical meaning", a formal "idealized" computer:
the *random access machine*, or RAM. A RAM consists of an unbounded sequence of memory cells
`m[0], m[1], m[2], …`, each storing an arbitrary integer, together with a *program*: a finite
sequence of instructions `I₀, I₁, …`. Each instruction is one of three kinds:

- an *arithmetic* instruction `γ ← α ? β`, where `?` is one of addition, subtraction,
  multiplication, or integer division, the source operands `α`, `β` are of the form `c`, `m[a]`, or
  `m[m[a]]`, and the destination `γ` is of the form `m[a]` or `m[m[a]]`;
- a *branching* instruction `IF α ▷ β GOTO i`, where `▷` is one of the comparisons
  `=, ≠, <, >, ≤, ≥`, the operands are as above, and `i` is the index of an instruction;
- the `HALT` instruction.

A RAM works by executing instruction `I₀` and continues to execute instructions, following
branching instructions as appropriate, until a `HALT` instruction is reached. To determine the
running time of a program on a given input, the source charges 1 unit of time to each instruction
executed.

This module is the reusable foundation: the machine and its instruction set are bundled as the
`RAM` structure with the `Operand` and `Instr` datatypes, and the machine's two observable
behaviours — the unit-cost running time and the step-indexed execution relation reaching `HALT` —
are named `unitCost` and `runsToIn`. Later running-time statements of the chapter quantify over an
explicit `(M : RAM)`, hypothesize `runsToIn M t`, and feed `unitCost M t` into the big-O estimates
of `Ch3.Definition_3_2_1_Eventually`.
-/

public section

namespace Machine

/-- The source's operand shapes `α`, `β` of an arithmetic or branching instruction: the integer
constant `c`, the cell `m[a]`, or the indirect cell `m[m[a]]`, with `a` a non-negative integer
(address) constant. -/
inductive Operand where
  /-- The integer constant `c` of the source. -/
  | const (c : ℤ)
  /-- The direct memory cell `m[a]`. -/
  | cell (a : ℕ)
  /-- The indirect memory cell `m[m[a]]`, where the inner value `m[a]` is read as an address. -/
  | indirect (a : ℕ)

/-- The source's arithmetic operations `?`: addition, subtraction, multiplication, and integer
division `⌊·/·⌋`. -/
inductive ArithOp where
  /-- Addition. -/
  | add
  /-- Subtraction. -/
  | sub
  /-- Multiplication. -/
  | mul
  /-- Integer division `⌊·/·⌋`. -/
  | div

/-- The source's comparison operations `▷`: `=`, `≠`, `<`, `>`, `≤`, `≥`. -/
inductive Cmp where
  /-- Equality `=`. -/
  | eq
  /-- Disequality `≠`. -/
  | ne
  /-- Strict less-than `<`. -/
  | lt
  /-- Strict greater-than `>`. -/
  | gt
  /-- Less-than-or-equal `≤`. -/
  | le
  /-- Greater-than-or-equal `≥`. -/
  | ge

/-- The source's three instruction types. An *arithmetic* instruction `γ ← α ? β` evaluates `α ? β`
and stores the result in `γ`; a *branching* instruction `IF α ▷ β GOTO i` conditionally passes the
flow of control to instruction `Iᵢ`; the `halt` instruction halts execution. The destination `γ` is
restricted to `m[a]` or `m[m[a]]` as in the source. -/
inductive Instr where
  /-- The arithmetic instruction `γ ← α ? β`. -/
  | arithmetic (op : ArithOp) (α β : Operand) (a : ℕ) (indirect : Bool)
  /-- The branching instruction `IF α ▷ β GOTO i`. -/
  | branch (cmp : Cmp) (α β : Operand) (target : ℕ)
  /-- The `HALT` instruction. -/
  | halt

/-- The source's *idealized* random access machine: an unbounded sequence of memory cells
`memory : ℕ → ℤ`, each storing an arbitrary integer, together with a `program : ℕ → Instr` whose
instructions are numbered `I₀, I₁, …`. The program is finite, recorded by the length field
`programLen`: instruction `Iᵢ` is `halt` for every index `i ≥ programLen` (see
`RAM.IsProgram` and `RAM.program_eq_halt_of_programLen_le`). -/
structure RAM where
  /-- The unbounded sequence of memory cells `m[0], m[1], …`, each storing an arbitrary integer. -/
  memory : ℕ → ℤ
  /-- The machine's program, its instructions numbered `I₀, I₁, …`. -/
  program : ℕ → Instr
  /-- The number of instructions in the finite program. -/
  programLen : ℕ

namespace RAM

/-- The source's finiteness condition on a RAM program: the program consists of the finite sequence
`I₀, …, I_{programLen - 1}` of instructions, so every index at or beyond `programLen` holds the
`halt` instruction. -/
def IsProgram (M : RAM) : Prop :=
  ∀ i : ℕ, M.programLen ≤ i → M.program i = Instr.halt

/-- The source charges 1 unit of time to each instruction executed, so the running time of a
computation that executes `n` instructions is `unitCost M n = n`. This is the cost surface that
later statements feed into the chapter's big-O running-time estimates. -/
def unitCost (_M : RAM) (n : ℕ) : ℕ :=
  n

/-- The source's unit-cost accounting: a computation executing `n` instructions takes `unitCost M n`
units of time, namely `n`. This is the companion unfolding of `RAM.unitCost`. -/
theorem unitCost_spec (M : RAM) (n : ℕ) : unitCost M n = n :=
  sorry

/-- The arithmetic value of an operand in the memory state `s : ℕ → ℤ`: the constant `c` evaluates
to `c`, the direct cell `m[a]` to `s a`, and the indirect cell `m[m[a]]` to `s (s a).toNat`, reading
the (non-negative) inner value as an address. -/
def Operand.eval (s : ℕ → ℤ) : Operand → ℤ
  | .const c => c
  | .cell a => s a
  | .indirect a => s (s a).toNat

/-- The result of an arithmetic operation `?` on the source's operands `α ? β`: addition,
subtraction, multiplication, and integer division `⌊α / β⌋`. -/
def ArithOp.eval (op : ArithOp) (x y : ℤ) : ℤ :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => Int.fdiv x y

/-- The truth of a comparison `▷` on the source's operands `α ▷ β`. -/
def Cmp.eval (cmp : Cmp) (x y : ℤ) : Prop :=
  match cmp with
  | .eq => x = y
  | .ne => x ≠ y
  | .lt => x < y
  | .gt => x > y
  | .le => x ≤ y
  | .ge => x ≥ y

/-- The address written by the destination `γ` of an arithmetic instruction: the direct cell `m[a]`
writes address `a`, while the indirect destination `m[m[a]]` writes the address held in `m[a]`. -/
def destAddr (s : ℕ → ℤ) (a : ℕ) (indirect : Bool) : ℕ :=
  if indirect then (s a).toNat else a

/-- Direct operands and constants are valid. An indirect operand must hold a natural address. -/
def Operand.addressValid (s : ℕ → ℤ) : Operand → Bool
  | .indirect a => decide (0 ≤ s a)
  | _ => true

/-- The six comparisons as executable branch conditions. -/
def Cmp.test (cmp : Cmp) (x y : ℤ) : Bool :=
  match cmp with
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)
  | .lt => decide (x < y)
  | .gt => decide (x > y)
  | .le => decide (x ≤ y)
  | .ge => decide (x ≥ y)

/-- Evaluate one instruction. Branches preserve all memory. An invalid indirect address,
division by zero, and HALT have no successor. -/
def nextState? (M : RAM) (state : ℕ × (ℕ → ℤ)) : Option (ℕ × (ℕ → ℤ)) :=
  let (pc, s) := state
  match M.program pc with
  | .arithmetic op α β a indirect =>
      let x := Operand.eval s α
      let y := Operand.eval s β
      let validDivisor := match op with
        | .div => decide (y ≠ 0)
        | _ => true
      if Operand.addressValid s α && Operand.addressValid s β && validDivisor &&
          (!indirect || decide (0 ≤ s a)) then
        some (pc + 1, Function.update s (destAddr s a indirect) (ArithOp.eval op x y))
      else none
  | .branch cmp α β target =>
      if Operand.addressValid s α && Operand.addressValid s β then
        some (if Cmp.test cmp (Operand.eval s α) (Operand.eval s β) then target else pc + 1, s)
      else none
  | .halt => none

/-- A machine step is the transition returned by the executable instruction semantics. -/
def Step (M : RAM) (s t : ℕ × (ℕ → ℤ)) : Prop :=
  M.nextState? s = some t

/-- A single step determines both the program counter and all resulting cells. -/
theorem Step.deterministic {M : RAM} {s t u : ℕ × (ℕ → ℤ)}
    (ht : Step M s t) (hu : Step M s u) : t = u :=
  Option.some.inj (ht.symm.trans hu)

/-- A step-indexed execution of the RAM: `runsInSteps M t s s'` holds when, starting from the
machine state `s : ℕ × (ℕ → ℤ)` (program counter and memory), the machine reaches state `s'` after
exactly `t` steps, following branching instructions as appropriate. It allows nontermination: for an
`M` and `t` whose computation does not reach a state after `t` steps, it simply fails to hold. This
is the reusable execution relation underlying `RAM.runsToIn` and `RAM.halts`. -/
def runsInSteps (M : RAM) : ℕ → (ℕ × (ℕ → ℤ)) → (ℕ × (ℕ → ℤ)) → Prop
  | 0, s, s' => s' = s
  | t + 1, s, s' => ∃ s'', runsInSteps M t s s'' ∧ Step M s'' s'

/-- A RAM *runs to `HALT` in `t` steps* on the prescribed input when, starting from instruction `I₀`
on the initial memory state `s`, the machine reaches a state whose program counter addresses the
`HALT` instruction after exactly `t` executed instructions. This is the source's "executing
instruction `I₀`, and continues to execute instructions … until a `HALT` instruction is reached",
with `unitCost M t = t` the charged running time. -/
def runsToIn (M : RAM) (s : ℕ → ℤ) (t : ℕ) : Prop :=
  ∃ s', runsInSteps M t (0, s) s' ∧ M.program s'.1 = Instr.halt

/-- A RAM *halts* on the prescribed input when it reaches a `HALT` instruction in some number of
steps. Nontermination is representable: `halts M s` simply fails to hold for a computation
that never reaches `HALT`. -/
def halts (M : RAM) (s : ℕ → ℤ) : Prop :=
  ∃ t : ℕ, runsToIn M s t

/-- The source's *running time* of the idealized RAM on the prescribed input, "we charge 1 unit of
time to each instruction executed": the number of instructions a terminating computation of `M` from
the initial memory `s` executes — an explicit natural number, not a step bound. It is defined by
selecting the step count `t` of a run reaching a `HALT` instruction and transporting it along the
step count of `unitCost`, so `runningTime M s = unitCost M t` for such a `t` (see
`RAM.runningTime_spec`); for a computation that never reaches `HALT` the count is the uninformative
value `0`. -/
noncomputable def runningTime (M : RAM) (s : ℕ → ℤ) : ℕ :=
  @dite ℕ (∃ t : ℕ, runsToIn M s t) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)

/-- Companion computation rule for the running time: a computation reaching a `HALT` instruction in
exactly `t` executed instructions takes `unitCost M t = t` units of time, `runningTime M s = t`.
This binds the explicit instruction count `runningTime M s` to the step bound of the execution
relation. -/
theorem runningTime_spec (M : RAM) (s : ℕ → ℤ) {t : ℕ} (h : runsToIn M s t) :
    runningTime M s = t :=
  sorry

/-- Companion step-recursion lemma for the execution relation: a computation has run for zero steps
exactly when it has not moved, so `runsInSteps M 0 s s'` holds precisely when `s' = s`. -/
theorem runsInSteps_zero (M : RAM) (s s' : ℕ × (ℕ → ℤ)) :
    runsInSteps M 0 s s' ↔ s' = s :=
  sorry

/-- Companion step-recursion lemma for the execution relation: a computation has run for `t + 1`
steps exactly when it reaches some intermediate state after `t` steps and then takes one more
`Step`. -/
theorem runsInSteps_succ (M : RAM) (t : ℕ) (s s' : ℕ × (ℕ → ℤ)) :
    runsInSteps M (t + 1) s s' ↔
      ∃ s'', runsInSteps M t s s'' ∧ Step M s'' s' :=
  sorry

/-- Halting is exactly running to `HALT` in some number of steps: this `_iff` exposes the
`∃ t` step-bound reading of the halting predicate. -/
theorem halts_iff (M : RAM) (s : ℕ → ℤ) :
    halts M s ↔ ∃ t : ℕ, runsToIn M s t :=
  sorry

/-- The source's finiteness of a RAM program, made explicit: every instruction index at or
beyond the program length holds `halt`. This is the unfolding of `RAM.IsProgram`. -/
theorem isProgram_iff (M : RAM) :
    IsProgram M ↔ ∀ i : ℕ, M.programLen ≤ i → M.program i = Instr.halt :=
  sorry

/-- The finiteness condition on a RAM program entails that instruction `Iᵢ` is `halt` whenever
`programLen ≤ i`; this is the usable form of `RAM.IsProgram`. -/
theorem program_eq_halt_of_programLen_le (M : RAM) (h : IsProgram M) {i : ℕ}
    (hi : M.programLen ≤ i) : M.program i = Instr.halt :=
  sorry

/-- The length-indexed finiteness form of a RAM program: a program is finite exactly when its
instructions vanish past the length field, `program i = halt` for every `i ≥ programLen`. -/
theorem isProgram_iff_programLen (M : RAM) :
    IsProgram M ↔
      ∀ i : ℕ, M.programLen ≤ i → M.program i = Instr.halt :=
  sorry


end RAM
end Machine

end
