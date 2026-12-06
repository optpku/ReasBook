/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Assumption_5_4_1_CostModel

@[expose] public section

/-!
# Assumption 5.4.1: constant-time word-sized arithmetic in the running-time analysis

Source (Shoup, §5.4 "The sieve of Eratosthenes"):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 133.





This is the standing cost convention for the running-time analysis of the sieve: each arithmetic
operation performed on an array index — hence on a value that fits in a single machine word — is
charged one unit of time, independent of the dictionary size `n`. It sharpens the chapter's general
unit-cost machine model (the idealized RAM of `Ch3.Remark_3_3_1_RAM`, one unit per instruction
executed) by fixing the charge for each index arithmetic instruction at the single machine word `1`.

The reusable model is `Nat.WordArithmeticCostModel` of `Ch5/Assumption_5_4_1_CostModel`: a bit
length `w` for the machine word, the constant charge `opCost n = 1`, and the word-sized predicate
`isWordSized v ↔ Nat.size v ≤ w` carrying the source's justification.
-/

/-- Assumption 5.4.1: the sieve running-time cost convention. For a machine word of size `w`, every
arithmetic operation is charged the constant unit time `1`, independent of the dictionary size `n`
("all arithmetic operations take constant time"), and a value fits in a single machine word exactly
when its bit length `Nat.size` is at most `w` (the numbers computed "are used as array indices and
thus should fit in single machine words"). This is the single source-facing entry: it exposes the
word-sized-arithmetic model `Nat.WordArithmeticCostModel` of the foundation module together with its
two defining clauses. -/
theorem WordArithmeticCostModel.wordArithmetic_cost_convention (w : ℕ)
    (M : Nat.WordArithmeticCostModel w) :
    (∀ n, M.opCost n = 1) ∧ (∀ v, M.isWordSized v ↔ Nat.size v ≤ w) :=
  ⟨fun n ↦ Nat.WordArithmeticCostModel.cost_eq_one M n,
    fun v ↦ Nat.WordArithmeticCostModel.isWordSized_iff M v⟩
