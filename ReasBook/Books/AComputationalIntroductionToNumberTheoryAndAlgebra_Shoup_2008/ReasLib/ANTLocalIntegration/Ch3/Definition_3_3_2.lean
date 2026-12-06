/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_3_2_Program

/-!
# Definition 3.3.2: programs and their instruction types

The source's §3.2 "Machine models and complexity theory" says: "A program consists of a finite
sequence of instructions `I₀, I₁, …`, where each instruction is of one of the following types":
an arithmetic instruction `γ ← α ? β`, a branching instruction `IF α ▷ β GOTO i`, or the `HALT`
instruction.

The canonical formal owner of a program is the structure `Machine.Program` of the reusable
foundation module `Ch3.Definition_3_3_2_Program`: its data is the instruction sequence
`instrs : ℕ → Instr` (the source's `I₀, I₁, …`) together with the length `length`, and the
source's
finiteness condition is the `Prop`-valued predicate `Machine.Program.IsFinite`. The instruction
*types* were already fixed by the inductive `Machine.Instr` of Definition 3.3.1's foundation module,
whose constructors `Instr.arithmetic`, `Instr.branch`, and `Instr.halt` are exactly the source's
three kinds, so they are reused rather than re-declared.

This target introduces no competing owner: it recovers the source's two defining clauses — the
finite sequence of instructions, and the trichotomy of instruction types — as the labeled atomic
entries below, thin source-facing bridges onto that owner.
-/

public section

namespace Machine

/-- Definition 3.3.2 (1): a program consists of a finite sequence of instructions `I₀, I₁, …` —
the observable instruction sequence `P.instrs` together with its finiteness `P.IsFinite`, so
that
instruction `Iᵢ` is `halt` for every index `i ≥ P.length`. This recovers the source's "finite
sequence of instructions" over the canonical program owner `Machine.Program`. -/
theorem definition_3_3_2_program_finite (P : Program) :
    P.IsFinite ↔ ∀ i : ℕ, P.length ≤ i → P.instrs i = Instr.halt :=
  Program.isFinite_iff P

/-- Definition 3.3.2 (2): each instruction is of one of the source's three types — an arithmetic
instruction `γ ← α ? β`, a branching instruction `IF α ▷ β GOTO i`, or the `HALT` instruction.
This is the case trichotomy of the already-owned instruction type `Machine.Instr`, recovered as a
thin
source-facing bridge without re-declaring the constructors. -/
theorem definition_3_3_2_instr_trichotomy (I : Instr) :
    (∃ (op : ArithOp) (α β : Operand) (a : ℕ) (indirect : Bool),
        I = Instr.arithmetic op α β a indirect) ∨
      (∃ (cmp : Cmp) (α β : Operand) (target : ℕ), I = Instr.branch cmp α β target) ∨
        I = Instr.halt :=
  sorry

end Machine

-- Canonical anchors: the reusable program owner and its source clauses, together with the
-- already-owned instruction types reused for Definition 3.3.2 (2).
open Machine in
#check Program
open Machine in
#check Program.IsFinite
open Machine in
#check Program.ofInstrs
open Machine in
#check Program.get
open Machine in
#check Program.getD
open Machine in
#check Program.ofRAM
open Machine in
#check Program.isFinite_iff
open Machine in
#check Program.get_eq_halt_of_length_le
open Machine in
#check Program.ofRAM_isFinite
open Machine in
#check @Instr
open Machine in
#check @Instr.arithmetic
open Machine in
#check @Instr.branch
open Machine in
#check @Instr.halt
