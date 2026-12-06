/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Assumption_3_3_2_MemoryBound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Assumption 3.3.2: the polynomial memory requirement of §3.2

The source's §3.2 "Machine models and complexity theory" accompanies its definition of polynomial
time with a standing modelling requirement (source Assumption 3.3.2): for a polynomial-time
algorithm, "all numbers stored in memory are at most `a' n^{b'} + c'` in absolute value, for some
constants `a'`, `b'`, and `c'`". The source underlines that this is an *additional* restriction, not
a consequence of polynomial running time; without it a program could do arithmetic on huge numbers
at unit cost, and thereby appear efficient while solving problems that are not otherwise tractable
(see §3.6, Remark 3.10.1).

The requirement is owned by the reusable predicate `Ch3.IsPolynomialMemoryBound` in
`Ch3/Assumption_3_3_2_MemoryBound.lean`, stated over an explicit input size `n : ℕ` and memory state
`s : ℕ → ℤ`: every stored number satisfies `|s addr| ≤ a * n ^ b + c` for some constants `a`, `b`,
and `c`. That predicate is the labelled declaration for this item; this target file is the thin
source-facing entry that re-exports it and records, in the `#check` block below, the chapter
vocabulary it is stated with. The later §3.2 sentence for *general* (non-polynomial-time)
algorithms, "after executing `t` instructions, all numbers stored in memory are at most
`a' (n + t)^{b'} + c'` in absolute value", is a separate clause and is not part of this entry.
-/

open Filter Asymptotics

namespace Ch3

public section

/-- Assumption 3.3.2: for a polynomial-time algorithm, all numbers stored in memory are at most
`a' n^{b'} + c'` in absolute value, for some constants `a'`, `b'`, and `c'`.

This labelled entry names the reusable predicate `Ch3.IsPolynomialMemoryBound`, which states the
requirement over an explicit input size `n : ℕ` and memory state `s : ℕ → ℤ` (the chapter's RAM
memory carrier, see `Machine.RAM.memory`): `∃ a b c : ℕ, ∀ addr : ℕ, |s addr| ≤ a * n ^ b + c`. It
is a standing modelling restriction on which computations count as polynomial time, not a
consequence of polynomial running time; the source's later sentence for general (non-polynomial-
time) algorithms, "after executing `t` instructions, all numbers stored in memory are at most
`a' (n + t)^{b'} + c'` in absolute value", is a separate clause and is not part of this entry. -/
theorem assumption_3_3_2_polynomialMemoryBound (n : ℕ) (s : ℕ → ℤ) :
    IsPolynomialMemoryBound n s ↔ ∃ a b c : ℕ, ∀ addr : ℕ, (s addr).natAbs ≤ a * n ^ b + c :=
  isPolynomialMemoryBound_iff n s

/-- A single polynomial bounds every cell at every reached state on every
admissible input. Input size counts the serialized memory cells. -/
@[expose] def UniformPolynomialMemoryBound (program : ANTLocal.IntRAM.Program)
    (domain : List ℤ → Prop) : Prop :=
  ∃ a b c : ℕ, ∀ input : List ℤ, domain input →
    ∀ elapsed : ℕ, ∀ state : ANTLocal.IntRAM.State,
      ANTLocal.IntRAM.run program ⟨0, ANTLocal.IntRAM.inputMemory input⟩ elapsed = some state →
      ∀ addr : ℕ, (state.memory addr).natAbs ≤
        a * (ANTLocal.IntRAM.serialize input).length ^ b + c

/-- For algorithms without a polynomial time bound, the source permits magnitude polynomial
in input size plus the actual number of elapsed instructions. -/
@[expose] def UniformExecutionMemoryGrowth (program : ANTLocal.IntRAM.Program)
    (domain : List ℤ → Prop) : Prop :=
  ∃ a b c : ℕ, ∀ input : List ℤ, domain input →
    ∀ elapsed : ℕ, ∀ state : ANTLocal.IntRAM.State,
      ANTLocal.IntRAM.run program ⟨0, ANTLocal.IntRAM.inputMemory input⟩ elapsed = some state →
      ∀ addr : ℕ, (state.memory addr).natAbs ≤
        a * ((ANTLocal.IntRAM.serialize input).length + elapsed) ^ b + c

/-- The book's polynomial-time RAM has both a uniform time limit and the
independent polynomial bound on stored magnitudes. -/
@[expose] def IsPolynomialRAM (program : ANTLocal.IntRAM.Program) (domain : List ℤ → Prop) : Prop :=
  UniformPolynomialMemoryBound program domain ∧
    ∃ a b c : ℕ, ∀ input : List ℤ, domain input →
      ∃ elapsed : ℕ, ∃ state : ANTLocal.IntRAM.State,
        elapsed + 1 ≤ a * (ANTLocal.IntRAM.serialize input).length ^ b + c ∧
        ANTLocal.IntRAM.run program ⟨0, ANTLocal.IntRAM.inputMemory input⟩ elapsed = some state ∧
        program.getD state.pc .halt = .halt

-- Assumption 3.3.2, `#check` block for the labelled entry: the polynomial memory requirement is
-- owned by `Ch3.IsPolynomialMemoryBound`, and the chapter vocabulary it is stated with is the
-- running time class `Ch3.IsPolynomialTime`, the RAM memory carrier `Machine.RAM.memory`, the §3.6
-- cell-length realism predicate `Ch3.IsBoundedCellLength`, and the bit-length magnitude
-- `Int.bitLength`.
#check Ch3.IsPolynomialMemoryBound

#check Ch3.isPolynomialMemoryBound_iff
#check Ch3.IsPolynomialTime
#check Machine.RAM.memory
#check Ch3.IsBoundedCellLength
#check Int.bitLength
#check Asymptotics.IsBigO
#check Asymptotics.IsBigOWith

end

end Ch3
