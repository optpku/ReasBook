/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_10_1_MemoryBound

/- Remark 3.3.3: the remark asserts no proposition of its own, but names two families of
already-owned formal vocabulary.

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 72. Lean references include `Ch3.Remark_3_7_9_Representation`.







(2) "each digit is bounded in order to fit into a memory cell": `Ch3.IsBoundedCellLength`
(Remark 3.10.1), a predicate over the RAM memory carrier `Machine.RAM.memory : ℕ → ℤ`. The
"more precise, formal restriction on the magnitude of numbers that may be stored in memory cells"
announced at the end of the remark is stated in Assumption 3.3.2 and is not part of this item. -/
#check Nat.digits
#check Nat.ofDigits
#check Nat.digits_lt_base
#check Int.baseBDigits
#check Int.baseBDigit
#check Int.baseBDigitCount
#check Ch3.IsBoundedCellLength
