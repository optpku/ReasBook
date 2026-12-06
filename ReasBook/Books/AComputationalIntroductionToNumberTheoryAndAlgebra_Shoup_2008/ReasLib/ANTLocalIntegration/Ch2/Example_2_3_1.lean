/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Example_2_3_1_Table

/-!
# Example 2.3.1: the table of `a * z mod 15` for `a = 1, …, 6`

The source (printed there as "Example 2.2") tabulates `a * z mod 15` for `z = 0, …, 14` and
`a = 1, …, 6`, and reads off: rows `2z` and `4z` are permutations of `0, …, 14`; row `3z` hits
exactly the multiples of `3` and repeats with period `5`; row `5z` hits exactly the multiples of
`5` and repeats with period `3`; row `6z` is a rearranged `3z` row and also has period `5`.

The concrete data is the total function `modFifteenTable a z = (a * z) % 15`, whose values on the
displayed six rows are pinned down by `modFifteenEntries_eq_rows` in the table module; the remaining
declarations are the source's congruence consequences, stated with `Int.ModEq` and `ZMod 15`
rather than through any new abstraction.
-/

public section

/-- Example 2.3.1 (1): the displayed second row is a permutation of the residues `0, …, 14`, so for
every `b` exactly one `z` with `0 ≤ z < 15` solves `2 * z ≡ b [ZMOD 15]`. -/
theorem permutation_two :
    ∀ b : ℤ, ∃! z : ℕ, z < 15 ∧ 2 * (z : ℤ) ≡ b [ZMOD 15] :=
  sorry

/-- Example 2.3.1 (2): multiplication by `2` permutes the residue classes modulo `15`, which is the
`ZMod 15` form of the second row being a permutation of `0, …, 14`. -/
theorem permutation_two_zmod :
    Function.Bijective fun z : ZMod 15 ↦ (2 : ZMod 15) * z :=
  sorry

/-- Example 2.3.1 (3): the displayed fourth row is a permutation of the residues `0, …, 14`, so for
every `b` exactly one `z` with `0 ≤ z < 15` solves `4 * z ≡ b [ZMOD 15]`. -/
theorem permutation_four :
    ∀ b : ℤ, ∃! z : ℕ, z < 15 ∧ 4 * (z : ℤ) ≡ b [ZMOD 15] :=
  sorry

/-- Example 2.3.1 (4): multiplication by `4` permutes the residue classes modulo `15`, which is the
`ZMod 15` form of the fourth row being a permutation of `0, …, 14`. -/
theorem permutation_four_zmod :
    Function.Bijective fun z : ZMod 15 ↦ (4 : ZMod 15) * z :=
  sorry

/-- Example 2.3.1 (5): the whole congruence `2 * z ≡ b [ZMOD 15]` is equivalent to `b` being one of
the entries of the second row. -/
theorem solvable_two_iff_attained (b : ℤ) :
    (∃ z : ℤ, 2 * z ≡ b [ZMOD 15]) ↔
      ∃ z : ℕ, z < 15 ∧ (modFifteenTable 2 z : ℤ) ≡ b [ZMOD 15] :=
  sorry

/-- Example 2.3.1 (6): the whole congruence `4 * z ≡ b [ZMOD 15]` is equivalent to `b` being one of
the entries of the fourth row. -/
theorem solvable_four_iff_attained (b : ℤ) :
    (∃ z : ℤ, 4 * z ≡ b [ZMOD 15]) ↔
      ∃ z : ℕ, z < 15 ∧ (modFifteenTable 4 z : ℤ) ≡ b [ZMOD 15] :=
  sorry

/-- Example 2.3.1 (7): the only numbers attained by the map `z ↦ 3 * z` modulo `15` are the
multiples of `3`. -/
theorem attained_three_iff (b : ℤ) :
    (∃ z : ℤ, 3 * z ≡ b [ZMOD 15]) ↔ (3 : ℤ) ∣ b :=
  sorry

/-- Example 2.3.1 (8): the third row repeats every five columns, namely
`3 * z ≡ 3 * z' [ZMOD 15]` if and only if `z ≡ z' [ZMOD 5]`. -/
theorem period_three (z z' : ℤ) :
    (3 * z ≡ 3 * z' [ZMOD 15]) ↔ z ≡ z' [ZMOD 5] :=
  sorry

/-- Example 2.3.1 (9): the only numbers attained by the map `z ↦ 5 * z` modulo `15` are the
multiples of `5`. -/
theorem attained_five_iff (b : ℤ) :
    (∃ z : ℤ, 5 * z ≡ b [ZMOD 15]) ↔ (5 : ℤ) ∣ b :=
  sorry

/-- Example 2.3.1 (10): the fifth row repeats every three columns, namely
`5 * z ≡ 5 * z' [ZMOD 15]` if and only if `z ≡ z' [ZMOD 3]`. -/
theorem period_five (z z' : ℤ) :
    (5 * z ≡ 5 * z' [ZMOD 15]) ↔ z ≡ z' [ZMOD 3] :=
  sorry

/-- Example 2.3.1 (11): the sixth row consists of exactly the values of the third row, so
`6 * z ≡ b [ZMOD 15]` is solvable if and only if `3 * z ≡ b [ZMOD 15]` is. -/
theorem row_six_attained_iff (b : ℤ) :
    (∃ z : ℤ, 6 * z ≡ b [ZMOD 15]) ↔ ∃ z : ℤ, 3 * z ≡ b [ZMOD 15] :=
  sorry

/-- Example 2.3.1 (12): the sixth row repeats after five columns, namely
`6 * z ≡ 6 * z' [ZMOD 15]` if and only if `z ≡ z' [ZMOD 5]`. -/
theorem row_six_period (z z' : ℤ) :
    (6 * z ≡ 6 * z' [ZMOD 15]) ↔ z ≡ z' [ZMOD 5] :=
  sorry

end
