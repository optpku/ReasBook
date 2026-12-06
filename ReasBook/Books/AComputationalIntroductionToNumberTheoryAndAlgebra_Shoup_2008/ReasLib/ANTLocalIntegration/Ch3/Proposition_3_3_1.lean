/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Assumption_3_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_1_RAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_10_1

/-!
# Proposition 3.3.1: the memory-magnitude restriction is essential

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 73.








The chapter already owns every ingredient of the provable content. The restriction "as we have done
above" is `Ch3.IsPolynomialMemoryBound` (Assumption 3.3.2), the polynomial bound `|s addr| ≤
a * n ^ b + c` on the magnitude of every stored number; the "polynomial number of arithmetic
operations" is the growth class `Ch3.IsPolynomialTime` (Remark 3.3.5) applied to the executed
instruction count; the unreasonable unrestricted regime is `Ch3.IsUnboundedCellLength` (Remark
3.10.1), and the arithmetic content of "huge numbers" is the separation fact
`Ch3.not_isPolynomialMemoryBound_exists_bitLength_gt`; the "one unit of time for each arithmetic
operation" accounting is `Machine.RAM.unitCost` (Remark 3.3.1).

This file is therefore a thin source-facing bridge, not a new owner. Clause `(1)` states that
restricting stored magnitudes *is* the §3.2 restriction, exposing its literal constant shape; clause
`(2)` states the consequence of dropping it — some cell already holds a number with more bits than
the input size `n`; clause `(3)` records the unit-cost accounting. The evaluative sentences
("intuitively 'wrong'", "cannot otherwise be solved in polynomial time") are retained as motivation
only: expressing them needs an algorithm/intractability owner the chapter does not have, and the
lower-bound reading would be an unprovable assertion rather than a statement (the same refusal
recorded for Remark 3.10.1).

The closing `#check` block records the reused vocabulary; it introduces nothing new.
-/

public section

namespace Ch3

/-- A RAM that repeatedly squares one cell, with no magnitude restriction. -/
def repeatedSquaringWordProgram : ANTLocal.IntRAM.Program :=
  [.arithmetic .mul (.direct 0) (.direct 0) (.direct 0),
   .branch .eq (.constant 0) (.constant 0) 0]

/-- A concrete illustration of the source's magnitude warning. In two instructions per
iteration the cell already grows to a number with exponentially many binary digits. -/
theorem repeatedSquaringWordProgram_growth (iterations : ℕ) :
    ∃ state : ANTLocal.IntRAM.State,
      ANTLocal.IntRAM.run repeatedSquaringWordProgram
        ⟨0, fun addr ↦ if addr = 0 then 2 else 0⟩ (2 * iterations) = some state ∧
      state.pc = 0 ∧ state.memory 0 = (2 : ℤ) ^ ((2 : ℕ) ^ iterations) :=
  sorry

/-- Proposition 3.3.1 (1): in defining polynomial time on a RAM it is essential to restrict the
magnitude of the numbers that may be stored in the memory cells, "as we have done above". This is
exactly the §3.2 requirement `Ch3.IsPolynomialMemoryBound` (Assumption 3.3.2): the stored
magnitudes are bounded by the source's literal polynomial `a * n ^ b + c` for some constants `a`,
`b`, and `c`. -/
theorem proposition_3_3_1_memory_restriction_essential (n : ℕ) (s : ℕ → ℤ) :
    IsPolynomialMemoryBound n s ↔
      ∃ a b c : ℕ, ∀ addr : ℕ, (s addr).natAbs ≤ a * n ^ b + c :=
  sorry

/-- Proposition 3.3.1 (2): without the magnitude restriction a program "could perform arithmetic on
huge numbers", so that — over the chapter's size measure `Int.bitLength`, the source's `len` — some
memory cell holds a number with strictly more bits than the input size `n`. Dropping the §3.2
requirement `Ch3.IsPolynomialMemoryBound n s` therefore admits cell contents exceeding the input
size, the expressible meaning of "huge numbers" here. -/
theorem proposition_3_3_1_unrestricted_operand_consequence (n : ℕ) (s : ℕ → ℤ)
    (hs : ¬ IsPolynomialMemoryBound n s) :
    ∃ a : ℕ, n < Int.bitLength (s a) :=
  sorry

/-- Proposition 3.3.1 (3): under the RAM model the machine is "charged just one unit of time for
each arithmetic operation", so a computation executing `t` instructions costs `Machine.RAM.unitCost
M t = t` units of time independently of the magnitudes involved. This is the accounting under which
the unrestricted regime of clause (2) is cheap. -/
theorem proposition_3_3_1_unit_cost_invariant (M : Machine.RAM) (t : ℕ) :
    Machine.RAM.unitCost M t = t :=
  sorry

end Ch3

end

-- Proposition 3.3.1: the reused vocabulary of the observation — the §3.2 magnitude restriction, the
-- polynomial running-time growth class, the unrestricted-cell regime, the "huge numbers" separation
-- fact, the unit-cost accounting, and the chapter's size measure `len = Int.bitLength`.
#check Ch3.IsPolynomialMemoryBound
#check Ch3.IsPolynomialTime
#check Ch3.IsUnboundedCellLength
#check Ch3.not_isPolynomialMemoryBound_exists_bitLength_gt
#check Machine.RAM
#check Machine.RAM.unitCost
#check Int.bitLength
