/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Example_14_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_6_1_ExtendedElimination
public import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

/-!
# Example 14.6.3: the row-operation matrix `X` of a Gaussian elimination run

Continuing the run of Example 14.6.2 over `ℤ₃`, extended Gaussian elimination initializes `X` to the
`3 × 3` identity matrix and then performs the same five row operations on `X` that it performs on
`A = !![0, 1, 1; 2, 1, 2; 2, 2, 0]`. The source displays the chain

`1 → Row1 ↔ Row2 → Row1 ← [2] · Row1 → Row3 ← Row3 - [2] · Row1 → Row1 ← Row1 - [2] · Row2
→ Row3 ← Row3 - Row2`

ending in `X = !![1, 2, 0; 1, 0, 0; 2, 2, 1]`, where an entry `[a]` is the numeral `a` in `ZMod 3`.

Following Example 14.6.2, the chain is recorded as the same explicit operation list acting on `X`
by left multiplication by the corresponding elementary matrix
(`Matrix.ExtendedGaussianElimination.applyOpX`); `example14_6_3_states` lists the six displayed
matrices, and the chain's end is stated as the single fold theorem
`example14_6_3_displayed_final`.
-/

public section

namespace Matrix.GaussianElimination

/-- The five elementary row operations performed on `X` in Example 14.6.3, in source order: swap the
first two rows, scale the first row by `[2] = 2`, add `-[2] = 1` times the first row to the third,
add `-[2] = 1` times the second row to the first, and add `-1 = 2` times the second row to the
third. These are the operations of Example 14.6.2. -/
def example14_6_3_ops : List (ElementaryRowOp (Fin 3) (ZMod 3)) :=
  [ ElementaryRowOp.swapRows 0 1,
    ElementaryRowOp.scaleRow 0 (2 : ZMod 3) (by decide),
    ElementaryRowOp.addRow 2 0 (by decide) (1 : ZMod 3),
    ElementaryRowOp.addRow 0 1 (by decide) (1 : ZMod 3),
    ElementaryRowOp.addRow 2 1 (by decide) (2 : ZMod 3) ]

/-- The displayed intermediate matrices of Example 14.6.3, including the initial identity:
`scanl` applies the five displayed operations to `X` in order and keeps every intermediate state, so
the list has six entries, one more than `example14_6_3_ops`. -/
def example14_6_3_states : List (Matrix (Fin 3) (Fin 3) (ZMod 3)) :=
  example14_6_3_ops.scanl
    (fun C op ↦ ExtendedGaussianElimination.applyOpX op C)
    ((ExtendedGaussianElimination.initialX : Matrix (Fin 3) (Fin 3) (ZMod 3)))

/-- The final `X` of Example 14.6.3: the last displayed matrix
`!![1, 2, 0; 1, 0, 0; 2, 2, 1]`, where a source entry `[a]` is the numeral `a` in `ZMod 3`. -/
def example14_6_3_X : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, 2, 0; 1, 0, 0; 2, 2, 1]

/-- The entry formula for the final `X` of Example 14.6.3. -/
theorem example14_6_3_X_apply (i j : Fin 3) :
    example14_6_3_X i j = !![1, 2, 0; 1, 0, 0; 2, 2, 1] i j := sorry

/-- The displayed operation list of Example 14.6.3 has five entries. -/
theorem example14_6_3_ops_length : example14_6_3_ops.length = 5 := sorry

/-- The displayed state list of Example 14.6.3 has six entries. -/
theorem example14_6_3_states_length : example14_6_3_states.length = 6 := sorry

/-- The first entry of the displayed state list of Example 14.6.3 is the identity matrix, so `X` is
initialized to `1` as in the source. -/
theorem example14_6_3_states_head :
    example14_6_3_states.head? = some (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) := sorry

/-- Example 14.6.3: the displayed chain starts at the identity
`!![1, 0, 0; 0, 1, 0; 0, 0, 1]`. -/
theorem example14_6_3_state_0 :
    (example14_6_3_states[0]'
      (by simp +decide [example14_6_3_states_length])) = !![1, 0, 0; 0, 1, 0; 0, 0, 1] := sorry

/-- Example 14.6.3 (1): after `Row1 ↔ Row2`, the second displayed matrix of `X` is
`!![0, 1, 0; 1, 0, 0; 0, 0, 1]`. -/
theorem example14_6_3_state_1 :
    (example14_6_3_states[1]'
      (by simp +decide [example14_6_3_states_length])) = !![0, 1, 0; 1, 0, 0; 0, 0, 1] := sorry

/-- Example 14.6.3 (2): after `Row1 ← [2] · Row1`, the third displayed matrix of `X` is
`!![0, 2, 0; 1, 0, 0; 0, 0, 1]`. -/
theorem example14_6_3_state_2 :
    (example14_6_3_states[2]'
      (by simp +decide [example14_6_3_states_length])) = !![0, 2, 0; 1, 0, 0; 0, 0, 1] := sorry

/-- Example 14.6.3 (3): after `Row3 ← Row3 - [2] · Row1`, the fourth displayed matrix of `X` is
`!![0, 2, 0; 1, 0, 0; 0, 2, 1]`. -/
theorem example14_6_3_state_3 :
    (example14_6_3_states[3]'
      (by simp +decide [example14_6_3_states_length])) = !![0, 2, 0; 1, 0, 0; 0, 2, 1] := sorry

/-- Example 14.6.3 (4): after `Row1 ← Row1 - [2] · Row2`, the fifth displayed matrix of `X` is
`!![1, 2, 0; 1, 0, 0; 0, 2, 1]`. -/
theorem example14_6_3_state_4 :
    (example14_6_3_states[4]'
      (by simp +decide [example14_6_3_states_length])) = !![1, 2, 0; 1, 0, 0; 0, 2, 1] := sorry

/-- Example 14.6.3 (5): after `Row3 ← Row3 - Row2`, the last displayed matrix of `X` is
`!![1, 2, 0; 1, 0, 0; 2, 2, 1]`. -/
theorem example14_6_3_state_5 :
    (example14_6_3_states[5]'
      (by simp +decide [example14_6_3_states_length])) = !![1, 2, 0; 1, 0, 0; 2, 2, 1] := sorry

/-- Example 14.6.3: applying the five displayed elementary row operations of Example 14.6.2 to the
identity matrix of `X` yields the displayed final matrix `X = !![1, 2, 0; 1, 0, 0; 2, 2, 1]`. -/
theorem example14_6_3_displayed_final :
    example14_6_3_ops.foldl
        (fun C op ↦ ExtendedGaussianElimination.applyOpX op C)
        ((ExtendedGaussianElimination.initialX : Matrix (Fin 3) (Fin 3) (ZMod 3)))
      = example14_6_3_X := sorry

/-- The `X`-matrix after all five operations of Example 14.6.3 equals the canonical recursion
`Matrix.ExtendedGaussianElimination.XAt` evaluated at the operation count. -/
theorem example14_6_3_XAt_5 :
    ExtendedGaussianElimination.XAt example14_6_3_ops 5 = example14_6_3_X := sorry

/-- Example 14.6.3, consistency with Example 14.6.2: the row-operation matrix `X` produced by the
run satisfies `X * A = B` with `B = !![1, 0, 2; 0, 1, 1; 0, 0, 0]`, the reduced row echelon form of
Example 14.6.2. -/
theorem example14_6_3_XA_eq_B :
    example14_6_3_X * example14_6_2A = !![1, 0, 2; 0, 1, 1; 0, 0, 0] := sorry

end Matrix.GaussianElimination
