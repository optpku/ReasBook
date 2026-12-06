/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_1_RAM

/-!
# Assumption 3.3.1: prescribed input and output cells in a standardized format

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 72. Lean references include `Machine.RAM`, `Ch3.Remark_3_3_1_RAM`, `Machine.Instr`.







This module is the reusable foundation for that convention, as explicit raw data rather than a
canonical instance: a `Machine.Format α` is a standardized way of laying out a value of a data type
`α` in a finite list of cells, and a `Machine.RAM.IO` bundles a RAM with prescribed input and output
cell locations and such a format. The source fixes neither the format nor the locations, so every
convention is a caller-supplied value: `RAM.IO.initialMemory` places an input into the prescribed
cells, `RAM.withInput` is the initial machine state, and `RAM.output` reads the prescribed output
cells off a memory state.
-/

public section

namespace Machine

/-- A *standardized format* for data of type `α` stored in RAM cells: `encode` lays a value `x`
out in a finite list of integer cells, the `k`-th entry being the content of the cell prescribed for
position `k`; `decode` is the reading operation. The source does not fix a particular format, so it
is data supplied by each algorithm, with no faithfulness law imposed at this point. -/
structure Format (α : Type) where
  /-- The standardized layout of a value in a list of cells. -/
  encode : α → List ℤ
  /-- The reading of a value back from its cells, where available. -/
  decode : List ℤ → Option α

/-- The format with the given encoder and no decoder; a canonical way to supply a layout when only
writing data is relevant. -/
def Format.ofEncode {α : Type} (e : α → List ℤ) : Format α :=
  ⟨e, fun _ ↦ none⟩

/-- Companion computation rule for `Format.encode`: the encoder of `Format.ofEncode e` is `e`. -/
theorem Format.ofEncode_encode_apply {α : Type} (e : α → List ℤ) (x : α) :
    (Format.ofEncode e).encode x = e x :=
  sorry

/-- The `k`-th cell content laid out by a format for `x`, with `0` for positions beyond the end of
the layout. This is the addressing form of `Format.encode`, matching the total memory
`ℕ → ℤ`. -/
def Format.cell {α : Type} (F : Format α) (x : α) (a : ℕ) : ℤ :=
  (F.encode x).getD a 0

/-- Companion computation rule for `Format.cell`: the cell `a` of the layout of `x` is the `a`-th
entry of `F.encode x`, or `0` past the end. -/
theorem Format.cell_apply {α : Type} (F : Format α) (x : α) (a : ℕ) :
    F.cell x a = (F.encode x).getD a 0 :=
  sorry

end Machine

namespace Machine.RAM

/-- The source's convention for input and output of a RAM, made explicit: a `RAM` together with
prescribed input and output cell locations `inputCells`, `outputCells` and a standardized format for
each data type. The convention is data, not a property of the machine: different algorithms may use
different locations and formats. -/
structure IO where
  /-- The random access machine carrying out the computation. -/
  ram : RAM
  /-- The prescribed memory locations holding the input, position `k` stored in `inputCells[k]`. -/
  inputCells : List ℕ
  /-- The prescribed memory locations holding the output, position `k` read from
  `outputCells[k]`. -/
  outputCells : List ℕ
  /-- The standardized format used to lay data out in the prescribed cells. -/
  format : (α : Type) → Format α

/-- The input/output convention given by a RAM, prescribed input and output locations, and a family
of formats; a visible constructor for `RAM.IO`. -/
def IO.ofRam (M : RAM) (inCells outCells : List ℕ)
    (fmt : (α : Type) → Format α) : IO :=
  ⟨M, inCells, outCells, fmt⟩

/-- Companion computation rule for `IO.ram`: the machine of `IO.ofRam M …` is `M`. -/
theorem IO.ofRam_ram (M : RAM) (inCells outCells : List ℕ)
    (fmt : (α : Type) → Format α) :
    (IO.ofRam M inCells outCells fmt).ram = M :=
  sorry

/-- Companion computation rule for `IO.inputCells`: the input locations of `IO.ofRam M …` are the
given ones. -/
theorem IO.ofRam_inputCells (M : RAM) (inCells outCells : List ℕ)
    (fmt : (α : Type) → Format α) : (IO.ofRam M inCells outCells fmt).inputCells = inCells :=
  sorry

/-- Companion computation rule for `IO.outputCells`: the output locations of `IO.ofRam M …` are the
given ones. -/
theorem IO.ofRam_outputCells (M : RAM) (inCells outCells : List ℕ)
    (fmt : (α : Type) → Format α) : (IO.ofRam M inCells outCells fmt).outputCells = outCells :=
  sorry

/-- The standardized initial memory of a convention on input `x`: the input is laid out by the
format in the prescribed `inputCells`, position `k` of the layout stored in cell
`inputCells[k]`, and every unprescribed cell holds `0`. -/
def IO.initialMemory {α : Type} (io : IO) (x : α) : ℕ → ℤ :=
  fun a ↦
    ((io.inputCells.zip ((io.format α).encode x)).filterMap
        fun p ↦ if p.1 = a then some p.2 else none).head?.getD 0

/-- Assumption 3.3.1: the input `x` is found in the prescribed cells of the standardized initial
memory — position `k` of the layout `(io.format α).encode x` is stored in the prescribed cell
`io.inputCells[k]`, for every position `k < io.inputCells.length`. -/
theorem IO.isInput_cell {α : Type} (io : IO) (x : α) (hDistinct : io.inputCells.Nodup) (k : ℕ)
    (hk : k < io.inputCells.length) :
    io.initialMemory x (io.inputCells[k]'hk) = (io.format α).cell x k :=
  sorry

/-- Assumption 3.3.1: the prescribed cells of the standardized initial memory carry exactly the
layout of the input — the `inputCells` prefix of `io.initialMemory x` is
`(io.format α).encode x`, so a reader scanning the prescribed locations in order recovers the
standardized input. -/
theorem IO.inputCells_map_initialMemory {α : Type} (io : IO) (x : α)
    (hDistinct : io.inputCells.Nodup)
    (hLength : ((io.format α).encode x).length = io.inputCells.length) :
    io.inputCells.map (io.initialMemory x) = (io.format α).encode x :=
  sorry

/-- The RAM in its standardized initial state on input `x`, under the input/output convention
`io`: the machine `io.ram` whose memory is the standardized initial memory
`io.initialMemory x`. -/
def withInput {α : Type} (io : IO) (x : α) : RAM :=
  { io.ram with memory := io.initialMemory x }

/-- Assumption 3.3.1: the memory of the standardized initial machine state on input `x` is exactly
the standardizes layout of `x` at the prescribed locations, `(withInput io x).memory =
io.initialMemory x` (see `IO.isInput_cell` and `IO.inputCells_map_initialMemory`). -/
theorem withInput_memory {α : Type} (io : IO) (x : α) :
    (withInput io x).memory = io.initialMemory x :=
  sorry

/-- The output read off a memory state at the prescribed output locations: the contents of
`s (outCells[k])` for `k = 0, 1, …`, in the standardized output order. -/
def output (s : ℕ → ℤ) (outCells : List ℕ) : List ℤ :=
  outCells.map s

/-- Assumption 3.3.1: the output of a RAM computation is found in the prescribed cells — reading
the prescribed `outputCells` off the memory of the machine in state `M` in the standardized order
gives `M.memory` at those locations, `output M.memory outCells = outCells.map M.memory`. -/
theorem output_cells (M : RAM) (outCells : List ℕ) :
    output M.memory outCells = outCells.map M.memory :=
  sorry

/-- Companion membership reading of the output convention: the `k`-th output cell of
`output s outCells` is the content of the prescribed cell `outCells[k]`. -/
theorem output_getElem (s : ℕ → ℤ) (outCells : List ℕ) (k : ℕ)
    (hk : k < outCells.length) : (outCells.map s)[k]'(by simpa using hk) = s (outCells[k]'hk) :=
  sorry

end Machine.RAM

end
