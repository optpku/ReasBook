/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic

/-!
# Word-sized arithmetic carries constant unit cost

Reusable foundation for `Ch5/Assumption_5_4_1.lean` (source Assumption 5.4.1, §5.4 "The sieve of
Eratosthenes").

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 133.

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 133.



This is a sharpening of the chapter's general unit-cost machine model (the idealized RAM of
`Ch3.Remark_3_3_1_RAM`, which charges 1 unit of time per instruction executed). The owner here is
`Nat.WordArithmeticCostModel`, the convention that each arithmetic operation is charged the single
machine word `1`, with the source's justification recovered as the predicate `isWordSized` on the
meanings it fits in a machine word, i.e. its bit length `Nat.size` lies in the machine-word bound
`w`. The dictionary size `n` never enters the charge, which is the source's "constant time".
-/

public section

namespace Nat

/-- The §5.4 arithmetic cost convention: on a machine whose values occupy `w` bits, each arithmetic
operation is charged the constant word cost `opCost`, and a value is `isWordSized` when its bit
length `Nat.size` fits in that word. The final two fields pin the source's two clauses — constant
time (`opCost n = 1`) and "fits in single machine words" (`isWordSized v ↔ Nat.size v ≤ w`). -/
structure WordArithmeticCostModel (w : ℕ) where
  /-- Nonemptiness of the machine word: an empty word would make the convention vacuous. -/
  hnonempty : 0 < w
  /-- The time charged for one arithmetic operation, as a function of the dictionary size `n`. -/
  opCost : ℕ → ℕ
  /-- Assumption 5.4.1: every arithmetic operation takes constant time, the single word unit `1`,
  for every dictionary size `n`. -/
  opCost_eq : ∀ n, opCost n = 1
  /-- The source's justification predicate: the value is used as an array index and therefore
  "should fit in single machine word". -/
  isWordSized : ℕ → Prop
  /-- The values that fit in single machine words are exactly those of bit length at most `w`. -/
  isWordSized_iff_eq : ∀ v, isWordSized v ↔ Nat.size v ≤ w

/-- The canonical model: the charge is the constant `1` and a value counts as word-sized
exactly when its bit length fits in the `w`-bit word. This is the concrete data of Assumption 5.4.1,
exposed without any proof obligation. -/
def wordArithmeticCostModel (w : ℕ) (hw : 0 < w) : WordArithmeticCostModel w where
  hnonempty := hw
  opCost _ := 1
  opCost_eq _ := rfl
  isWordSized v := Nat.size v ≤ w
  isWordSized_iff_eq _ := Iff.rfl

/-- Assumption 5.4.1 (1), defining clause: under any model `M` the charge for an arithmetic
operation is the single machine word `1`, for every dictionary size `n`. This is the formal content
of "all arithmetic operations take constant time". -/
theorem WordArithmeticCostModel.cost_eq_one (M : WordArithmeticCostModel w) (n : ℕ) :
    M.opCost n = 1 :=
  M.opCost_eq n

/-- Assumption 5.4.1, source justification: a value is word-sized exactly when its bit length
`Nat.size` fits in the `w`-bit word, which is the formal reading of "should fit in single machine
words" for values used as array indices. -/
theorem WordArithmeticCostModel.isWordSized_iff (M : WordArithmeticCostModel w) (v : ℕ) :
    M.isWordSized v ↔ Nat.size v ≤ w :=
  M.isWordSized_iff_eq v

/-- Assumption 5.4.1 (2), the entailment: a value that fits in a single machine word, i.e. one used
as an array index, is charged the constant word cost `1`. The conclusion unfolds through the charge
clause `opCost_eq` and the word-sized hypothesis `hv` supplies the source's justification that the
value is an array-index value. -/
theorem WordArithmeticCostModel.word_sized_cost_eq_one (M : WordArithmeticCostModel w) {v : ℕ}
    (hv : M.isWordSized v) : M.opCost v = 1 := by
  have hsize : Nat.size v ≤ w := (M.isWordSized_iff_eq v).mp hv
  rw [M.opCost_eq]

end Nat

end
