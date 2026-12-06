/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Example_14_6_2_Data
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_3_ElementaryRowOp
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_3_RREF
public import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

/-!
# Example 14.6.2: a Gaussian elimination run over `ℤ₃`

The source runs the Gaussian elimination algorithm of Fig. 14.1 on
`A = !![0, 1, 1; 2, 1, 2; 2, 2, 0]` over `ℤ₃`, writing an entry `[a]` as the numeral `a` and the
rows `Row1, Row2, Row3` as the indices `0, 1, 2`. It displays the chain

`A → Row1 ↔ Row2 → Row1 ← [2] · Row1 → Row3 ← Row3 - [2] · Row1 → Row1 ← Row1 - [2] · Row2
→ Row3 ← Row3 - Row2`

ending in `B = !![1, 0, 2; 0, 1, 1; 0, 0, 0]`.

The chain is recorded here as five explicit elementary row operations applied to `A`;
`example14_6_2_states` lists the six displayed matrices. The source's claim that the chain produces
`B` is stated as the single fold theorem `example14_6_2_displayed_final`, rather than by assuming
the result of the generic elimination procedure.
-/

public section

namespace Matrix.GaussianElimination

/-- The five displayed elementary row operations of Example 14.6.2, in source order: swap the
first two rows, scale the first row by `[2] = 2`, add `-[2] = 1` times the first row to the third,
add `-[2] = 1` times the second row to the first, and add `-1 = 2` times the second row to the
third. -/
def example14_6_2_ops : List (ElementaryRowOp (Fin 3) (ZMod 3)) :=
  [ ElementaryRowOp.swapRows 0 1,
    ElementaryRowOp.scaleRow 0 (2 : ZMod 3) (by decide),
    ElementaryRowOp.addRow 2 0 (by decide) (1 : ZMod 3),
    ElementaryRowOp.addRow 0 1 (by decide) (1 : ZMod 3),
    ElementaryRowOp.addRow 2 1 (by decide) (2 : ZMod 3) ]

/-- The displayed intermediate matrices of Example 14.6.2, including the initial copy of `A`:
`scanl` applies the five displayed operations to `A` in order and keeps every intermediate state, so
the list has six entries, one more than `example14_6_2_ops`. -/
def example14_6_2_states : List (Matrix (Fin 3) (Fin 3) (ZMod 3)) :=
  example14_6_2_ops.scanl (fun C op ↦ op.act C) example14_6_2A

/-- The displayed operation list of Example 14.6.2 has five entries. -/
theorem example14_6_2_ops_length : example14_6_2_ops.length = 5 := sorry

/-- The displayed state list of Example 14.6.2 has six entries. -/
theorem example14_6_2_states_length : example14_6_2_states.length = 6 := sorry

/-- The first entry of the displayed state list of Example 14.6.2 is its initial state. -/
theorem example14_6_2_states_head :
    example14_6_2_states.head? = some example14_6_2A := sorry

/-- Example 14.6.2: after copying `A` into `B`, the displayed chain starts at
`!![0, 1, 1; 2, 1, 2; 2, 2, 0]`. -/
theorem example14_6_2_state_0 :
    (example14_6_2_states[0]'
      (by simp +decide [example14_6_2_states_length])) = !![0, 1, 1; 2, 1, 2; 2, 2, 0] := sorry

/-- Example 14.6.2 (1): after `Row1 ↔ Row2`, the second displayed matrix is
`!![2, 1, 2; 0, 1, 1; 2, 2, 0]`. -/
theorem example14_6_2_state_1 :
    (example14_6_2_states[1]'
      (by simp +decide [example14_6_2_states_length])) = !![2, 1, 2; 0, 1, 1; 2, 2, 0] := sorry

/-- Example 14.6.2 (2): after `Row1 ← [2] · Row1`, the third displayed matrix is
`!![1, 2, 1; 0, 1, 1; 2, 2, 0]`. -/
theorem example14_6_2_state_2 :
    (example14_6_2_states[2]'
      (by simp +decide [example14_6_2_states_length])) = !![1, 2, 1; 0, 1, 1; 2, 2, 0] := sorry

/-- Example 14.6.2 (3): after `Row3 ← Row3 - [2] · Row1`, the fourth displayed matrix is
`!![1, 2, 1; 0, 1, 1; 0, 1, 1]`. -/
theorem example14_6_2_state_3 :
    (example14_6_2_states[3]'
      (by simp +decide [example14_6_2_states_length])) = !![1, 2, 1; 0, 1, 1; 0, 1, 1] := sorry

/-- Example 14.6.2 (4): after `Row1 ← Row1 - [2] · Row2`, the fifth displayed matrix is
`!![1, 0, 2; 0, 1, 1; 0, 1, 1]`. -/
theorem example14_6_2_state_4 :
    (example14_6_2_states[4]'
      (by simp +decide [example14_6_2_states_length])) = !![1, 0, 2; 0, 1, 1; 0, 1, 1] := sorry

/-- Example 14.6.2 (5): after `Row3 ← Row3 - Row2`, the last displayed matrix is
`!![1, 0, 2; 0, 1, 1; 0, 0, 0]`, the reduced row echelon form `B`. -/
theorem example14_6_2_state_5 :
    (example14_6_2_states[5]'
      (by simp +decide [example14_6_2_states_length])) = !![1, 0, 2; 0, 1, 1; 0, 0, 0] := sorry

/-- Example 14.6.2: the displayed chain produces the stated reduced row echelon form
`B = !![1, 0, 2; 0, 1, 1; 0, 0, 0]` from `A` by the five displayed elementary row operations. -/
theorem example14_6_2_displayed_final :
    example14_6_2_ops.foldl (fun C op ↦ op.act C) example14_6_2A
      = !![1, 0, 2; 0, 1, 1; 0, 0, 0] := sorry

/-- Example 14.6.2: the displayed final matrix `B` is in reduced row echelon form. -/
theorem example14_6_2_final_isReducedRowEchelon :
    Ch14.IsReducedRowEchelon
      (!![1, 0, 2; 0, 1, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) (ZMod 3)) := sorry

end Matrix.GaussianElimination
