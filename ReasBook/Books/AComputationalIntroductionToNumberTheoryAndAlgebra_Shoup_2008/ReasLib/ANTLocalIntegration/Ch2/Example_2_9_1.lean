/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Fin.VecNotation

/-!
# Example 2.9.1: the squares in `Z_7^*`

Source (Shoup, §2.9; displayed in the source as Example 2.10). For `p = 7`, the elements of the
unit group `Z_7^*` are listed as `[±1]`, `[±2]`, `[±3]`, and squaring them shows that

`(Z_7^*)^2 = { [1]^2, [2]^2, [3]^2 } = { [1], [4], [2] }`.

The textbook owner of `(Z_n^*)^m` is `ZMod.Units.mthPowers`. The unit classes `[1], …, [6]` are the
values `sq 0, …, sq 5` of `ZMod.unitOfCoprime`, the square witnesses are `one`, `four`, `two`, and
the square set is the concrete finset `squareSet`.
-/

public section

namespace ZMod.Seven

/-- The class `[1]` modulo `7` as a unit, with underlying residue `[1]`. -/
def one : (ZMod 7)ˣ := ZMod.unitOfCoprime 1 (by decide)

/-- The class `[4]` modulo `7` as a unit. -/
def four : (ZMod 7)ˣ := ZMod.unitOfCoprime 4 (by decide)

/-- The class `[2]` modulo `7` as a unit. -/
def two : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide)

/-- The class `[3]` modulo `7` as a unit. -/
def three : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by decide)

/-- The six units in the displayed source order [1],[-1],[2],[-2],[3],[-3]. -/
def sq (k : Fin 6) : (ZMod 7)ˣ :=
  ![one, -one, two, -two, three, -three] k

/-- The unit `one` has underlying residue `[1]` modulo `7`. -/
theorem one_coe : (one : ZMod 7) = 1 :=
  sorry

/-- The unit `four` has underlying residue `[4]` modulo `7`. -/
theorem four_coe : (four : ZMod 7) = 4 :=
  sorry

/-- The unit `two` has underlying residue `[2]` modulo `7`. -/
theorem two_coe : (two : ZMod 7) = 2 :=
  sorry

/-- The unit `three` has underlying residue `[3]` modulo `7`. -/
theorem three_coe : (three : ZMod 7) = 3 :=
  sorry

/-- The listed units, in source order `[1], [-1], [2], [-2], [3], [-3]`: `sq 0 = [1]`. -/
theorem sq_eval_one : sq 0 = one := by decide

/-- The listed units, in source order `[1], [-1], [2], [-2], [3], [-3]`: `sq 1 = [-1]`. -/
theorem sq_eval_neg_one : sq 1 = -one := by decide

/-- The listed units, in source order `[1], [-1], [2], [-2], [3], [-3]`: `sq 2 = [2]`. -/
theorem sq_eval_two : sq 2 = two := by decide

/-- The listed units, in source order `[1], [-1], [2], [-2], [3], [-3]`: `sq 3 = [-2]`. -/
theorem sq_eval_neg_two : sq 3 = -two := by decide

/-- The listed units, in source order `[1], [-1], [2], [-2], [3], [-3]`: `sq 4 = [3]`. -/
theorem sq_eval_three : sq 4 = three := by decide

/-- The listed units, in source order `[1], [-1], [2], [-2], [3], [-3]`: `sq 5 = [-3]`. -/
theorem sq_eval_neg_three : sq 5 = -three := by decide

/-- Example 2.9.1: the six units `[1], [2], …, [6]` are exactly the elements of `Z_7^*`, the
source's listing of `Z_p^*` as `[±1], [±2], [±3]`. -/
theorem range_sq_eq_univ : Set.range sq = (Set.univ : Set (ZMod 7)ˣ) :=
  sorry

/-- Example 2.9.1: squaring the listed units gives `[1]^2 = [1]`. -/
theorem sq_zero_sq : (sq 0) ^ 2 = one := by decide

/-- Example 2.9.1: squaring the listed units gives `[2]^2 = [4]`. -/
theorem sq_two_sq : (sq 2) ^ 2 = four := by decide

/-- Example 2.9.1: squaring the listed units gives `[3]^2 = [2]`. -/
theorem sq_four_sq : (sq 4) ^ 2 = two := by decide

/-- Example 2.9.1: the three squares `[1]^2, [2]^2, [3]^2` of the listed representatives evaluate
to `[1], [4], [2]`, the displayed set `{ [1], [4], [2] }`. -/
def squareSet : Finset (ZMod 7)ˣ := {one, four, two}

/-- The displayed set `{ [1], [4], [2] }` is the image of the squaring map restricted to the three
representatives `[1], [2], [3]`. -/
theorem squareSet_eq_image :
    squareSet = (Finset.univ : Finset (Fin 3)).image
      (fun i : Fin 3 ↦ sq (![0, 2, 4] i) ^ 2) :=
  sorry

/-- Example 2.9.1: the squares of the units modulo `7` are exactly the classes `[1], [4], [2]`;
the displayed equality `(Z_7^*)^2 = { [1], [4], [2] }`. -/
theorem mthPowers_two_eq_squareSet :
    (ZMod.Units.mthPowers 7 2 : Set (ZMod 7)ˣ) = (squareSet : Set (ZMod 7)ˣ) :=
  sorry

/-- Example 2.9.1: a unit `α` lies in `(Z_7^*)^2` exactly when it is one of the classes
`[1], [4], [2]`. -/
theorem mem_mthPowers_two_iff {α : (ZMod 7)ˣ} :
    α ∈ ZMod.Units.mthPowers 7 2 ↔ α ∈ squareSet :=
  sorry

/-- Example 2.9.1: the square set `{ [1], [4], [2] }` has three elements. -/
theorem squareSet_card : squareSet.card = 3 := by decide

end ZMod.Seven

end

-- Example 2.9.1: the source's set `(Z_7^*)^2` of squares in the unit group modulo `7`, owned by
-- `ZMod.Units.mthPowers`, read through the defining membership criterion `α = β^2`.
#check (ZMod.Units.mthPowers 7 2)
#check (@ZMod.Units.mem_mthPowers 7 2)
#check (@ZMod.Units.pow_mem_mthPowers 7 2)
