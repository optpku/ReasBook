/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Basic

/-!
# Inputs and their memory-cell size

The source measures the size of an input instance as the number of memory cells used to represent
it. This module owns the concrete input carrier `Ch3.Input`, whose length-indexed values are the
used memory cells, the input-size measure `Ch3.inputSize`, and the transport maps between an input
and a full RAM memory state. It is independent of the source-facing item.
-/

namespace Ch3

public section

/-- An input instance of a problem: the memory cells `0, …, len - 1` that represent it,
indexed by the source's number of memory cells `len`, together with an entry `vals` for each used
cell. Unlike a full memory state `ℕ → ℤ`, this records which cells carry the input, so the
source's size measure is the observable datum `len` itself. -/
structure Input where
  /-- The number of memory cells used to represent the input. -/
  len : ℕ
  /-- The integers stored in the `len` used memory cells. -/
  vals : Fin len → ℤ

/-- The initial memory state of an input instance: the recorded values in the cells
`0, …, len - 1` and zero in every further cell. -/
def Input.toMemory (x : Input) : ℕ → ℤ :=
  fun i ↦ if h : i < x.len then x.vals ⟨i, h⟩ else 0

/-- The input represented by a `len`-cell memory state, keeping the contents of the `len` used
cells. This is the converse direction of `Input.toMemory` on used cells. -/
def Input.ofMemory (len : ℕ) (s : ℕ → ℤ) : Input :=
  ⟨len, fun i ↦ s i.val⟩

/-- Remark 3.3.5 (1): the source's measure of the size of an input, "the number of memory cells used
to represent it". An input records its used cells explicitly, and the size is the observable length
`x.len`, with `inputSize x = n` for an instance represented in `n` cells. -/
def inputSize (x : Input) : ℕ :=
  x.len

/-- Input-size normal form for `Ch3.inputSize`: the input size is the observable length of the
input's used memory cells. -/
theorem inputSize_eq_length (x : Input) : inputSize x = x.len :=
  sorry

/-- Memory-extension value lemma for `Ch3.Input.toMemory`: extending an input to a full memory
state by zero-padding recovers the input's recorded value in each of its `len` used cells. -/
theorem toMemory_vals (x : Input) (i : Fin x.len) :
    x.toMemory i.val = x.vals i :=
  sorry

/-- Zero-padding normal form of the input read from a memory state: the extended memory state of
the input read from a memory state at size `len` keeps the first `len` cells and zeroes every
further cell. -/
theorem toMemory_ofMemory_eq (len : ℕ) (s : ℕ → ℤ) :
    (Input.ofMemory len s).toMemory = fun i ↦ if i < len then s i else 0 :=
  sorry

/-- Input-size lemma for `Ch3.Input.ofMemory`: the size of the input read from a full memory
state at a chosen cell count is that cell count. -/
theorem inputSize_ofMemory (len : ℕ) (s : ℕ → ℤ) :
    inputSize (Input.ofMemory len s) = len :=
  sorry

end

end Ch3
