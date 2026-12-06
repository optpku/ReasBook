/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_1_RAM

/-!
# Definition 3.3.1: the random access machine (RAM)

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 71.



The canonical formal owner of that machine is the structure `Machine.RAM` declared in the reusable
foundation module `Ch3.Remark_3_3_1_RAM`: its field `memory : ℕ → ℤ` is the unbounded sequence of
integer-valued cells, and its fields `program : ℕ → Instr` and `programLen : ℕ` are the machine's
finite program, with the finiteness condition `Machine.RAM.IsProgram`. This target does not
introduce a competing RAM owner; it recovers the source's two defining clauses — the unbounded
integer memory and the program — as the labeled atomic entries below, thin source-facing bridges
onto that owner.
-/

public section

namespace Machine

/-- A textbook RAM carries a genuinely finite program and an integer-valued memory. -/
abbrev FiniteProgramRAM := {M : RAM // M.IsProgram}

def memoryCell (M : RAM) (a : ℕ) : ℤ :=
  M.memory a

/-- Definition 3.3.1 (2): the source's memory-cell access unfolds to the RAM's memory projection,
`memoryCell M a = M.memory a`; this is the normal-form companion of `memoryCell`. -/
theorem memoryCell_apply (M : RAM) (a : ℕ) : memoryCell M a = M.memory a :=
  sorry

/-- Definition 3.3.1 (3): the memory of a RAM is an unbounded sequence of cells — the source's
`m[0], m[1], …` is a total function `ℕ → ℤ`, so every address `a` carries an integer value. This is
the totality form of the source's "unbounded sequence of memory cells `m[0], m[1], …`, each of
which can store an arbitrary integer". -/
theorem ram_memory_total (M : RAM) : ∀ a : ℕ, ∃ z : ℤ, M.memory a = z :=
  fun a ↦ ⟨M.memory a, rfl⟩

/-- Definition 3.3.1 (4): the program of a RAM is finite — it consists of the sequence
`I₀, …, I_{programLen - 1}` of instructions, so instruction `Iᵢ` is `halt` for every index
`i ≥ programLen`. This is the source's clause "together with a program", delegating to the canonical
finiteness condition `Machine.RAM.IsProgram` of the RAM owner. -/
theorem ram_program_spec (M : RAM) :
    RAM.IsProgram M ↔ ∀ i : ℕ, M.programLen ≤ i → M.program i = Instr.halt :=
  RAM.isProgram_iff M

end Machine
