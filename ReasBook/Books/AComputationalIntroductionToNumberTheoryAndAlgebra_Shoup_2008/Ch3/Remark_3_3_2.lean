/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_1_RAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Assumption_3_3_2_MemoryBound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_10_1_MemoryBound

/-!
# Remark 3.3.2: the finite memory of real machines

The source's remark states the first limitation of actual machines: they have only finitely many
memory cells. It says this limitation "must be dealt with by either purchasing sufficient memory or
designing more space-efficient algorithms."

This is practical advice, not a mathematical assertion, so it is recorded as motivation only and
introduces no declaration. The mathematical content it contrasts with is the unbounded address space
of the idealized `Machine.RAM`, whose memory state is `memory : ℕ → ℤ`; the space requirements of a
real computation are expressed by the chapter's explicit constraints on that memory state,
`Ch3.IsPolynomialMemoryBound` and `Ch3.IsBoundedCellLength`.
-/

public section

/-
Remark 3.3.2: an actual machine has only finitely many memory cells, a limitation the source
says must be handled by "purchasing sufficient memory or designing more space-efficient
algorithms". The remark asserts no proposition. Its formal counterpart is the unbounded memory of
the idealized random access machine `Machine.RAM`, with memory state `Machine.RAM.memory : ℕ → ℤ`
and indirect addressing `Machine.Operand.indirect a` reading `m[m[a]]`; the chapter's space
constraints on that state are `Ch3.IsPolynomialMemoryBound` (Assumption 3.3.2) and
`Ch3.IsBoundedCellLength` (Remark 3.10.1), while `Ch3.Input` and `Ch3.inputSize` record the number
of memory cells used to represent an input. -/
#check Machine.RAM
#check Machine.RAM.memory
#check Machine.Operand.indirect
#check Ch3.Input
#check Ch3.inputSize
#check Ch3.IsPolynomialMemoryBound
#check Ch3.IsBoundedCellLength

end
