/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Assumption_3_3_1_InputOutput

/-!
# Assumption 3.3.1: input and output in memory cells instead of I/O instructions

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 72.




Both halves of the convention are owned by the reusable foundation
`Ch3.Assumption_3_3_1_InputOutput`:

- the instruction set `Machine.Instr` of `Machine.RAM` has no input or output constructor — its
  instructions are only `arithmetic`, `branch`, and `halt` — so all data flow happens through the
  memory `Machine.RAM.memory : ℕ → ℤ`;
- an input/output convention is the explicit bundled data `Machine.RAM.IO`: a RAM together with
  prescribed `inputCells`, `outputCells`, and a standardized `Machine.Format` for each data type.
  `Machine.RAM.withInput` places the standardized layout of an input into the prescribed input
  cells, and `Machine.RAM.output` reads the prescribed output cells off a memory state.

The source fixes no particular format or layout, so `RAM.IO` is never a canonical instance: each
algorithm supplies its own convention as an explicit value.
-/

open Machine
open Machine.RAM
open Machine.RAM.IO

public section

namespace Ch3

/-- Assumption 3.3.1: a RAM computation on input `x` under the input/output convention `io` starts
in the standardized initial state `withInput io x`, which carries the standardized
layout `(io.format α).encode x` in the prescribed cells `io.inputCells` and `0` elsewhere, and its
output is read off the prescribed cells `io.outputCells` by `output`.

Both directions are recorded: the prescribed input cells hold exactly the standardized layout of
the input (`io.inputCells.map (withInput io x).memory = (io.format α).encode x`), and
the output read at the prescribed cells is the memory content there in the standardized order. -/
theorem assumption_3_3_1_cells
    (io : IO) {α : Type} (x : α) (M : RAM)
    (hDistinct : io.inputCells.Nodup)
    (hLength : ((io.format α).encode x).length = io.inputCells.length) :
    (io.inputCells.map (withInput io x).memory = (io.format α).encode x) ∧
      output M.memory io.outputCells = io.outputCells.map M.memory :=
  sorry

/-- Assumption 3.3.1: the standardized initial state of a RAM on input `x` has memory
`io.initialMemory x`, in which position `k < io.inputCells.length` of the layout
`(io.format α).encode x` is found in the prescribed cell `io.inputCells[k]`. -/
theorem assumption_3_3_1_initialMemory
    (io : IO) {α : Type} (x : α) (hDistinct : io.inputCells.Nodup) {k : ℕ}
    (hk : k < io.inputCells.length) :
    (withInput io x).memory = io.initialMemory x ∧
      io.initialMemory x (io.inputCells[k]'hk) = (io.format α).cell x k :=
  sorry

-- Assumption 3.3.1, chapter vocabulary: the machine model carries no input/output instructions,
-- its instructions being `arithmetic`, `branch`, and `halt`, and its only data surface is the
-- integer memory `Machine.RAM.memory`; the convention is the bundled data `Machine.RAM.IO` with
-- a standardized `Machine.Format`.
#check Machine.Instr
#check Machine.RAM.memory
#check Machine.Format
#check Machine.RAM.IO
#check Machine.RAM.withInput
#check Machine.RAM.output

end Ch3

end
