/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_2_ColumnNullSpaceBasis
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_2_ColumnNullSpaceEquiv
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MatrixEncoding

/-!
# Exercise 14.8.2: computing a basis of the column null space of `A`

Shoup, Exercise 14.15. In the Gaussian elimination setup `X * A = B`, with `X` an invertible
`m × m` matrix and `B` an `m × n` matrix in reduced row echelon form with pivot count `r`, the
column null space of `A`, i.e. `{z ∈ F^{n×1} : Az = 0}` (`Ch14.columnNullSpace A`), has a basis
computed from `B` alone: for each free (non-pivot) column `j` of `B` one obtains the vector with
`1` in position `j`, `0` in the other free positions, and `-B(i, j)` in the `i`-th pivot position,
which is annihilated by `A` because `X * A = B` with `X` invertible. The resulting vectors form the
basis `Ch14.columnNullSpaceBasisOfReducedRowEchelon` of `columnNullSpace A` (owned by
`Ch14/Exercise_14_8_2_ColumnNullSpaceEquiv.lean`); its dimension companion is
`Ch14.finrank_columnNullSpace_eq_of_isUnit_mul`.

The basis construction uses `O(r(n - r))` additions, subtractions and multiplications in `F`.
The operation convention in §14.2 permits reporting equality tests separately.
-/

/-
Exercise 14.8.2: the main entry is the basis `Ch14.columnNullSpaceBasisOfReducedRowEchelon` of the
column null space of `A`. Given `A` and the reduced row echelon form `B = X * A` of `A`, with `X` an
invertible `m × m` matrix and pivot data of `B` with pivot map `p`, the free columns of `B` yield a
basis of the column null space of `A`: the `i`-th basis vector is the free-column vector of `B` with
`1` at `freeColumn i`, `0` at the other free columns, and `-B(i', freeColumn i)` at the `i'`-th
pivot column. -/
#check Ch14.columnNullSpaceBasisOfReducedRowEchelon

/-
Companion: the column null space of `A` has dimension `n - r`, where `r` is the pivot count of the
reduced row echelon form `B = X * A` of `A` with `X` invertible. -/
#check Ch14.finrank_columnNullSpace_eq_of_isUnit_mul

@[expose] public section

namespace Ch14

open Matrix ANTLocal.Computation

/-- Count the executed additions, subtractions and multiplications in a finite run. -/
noncomputable def nullSpaceArithmeticOperations {F : Type*} [Field F]
    (code : FieldRAM.Program) (input : FieldRAM.Input F) (fuel : ℕ) : ℕ :=
  (List.range fuel).foldl (fun count step =>
    let state := FieldRAM.run code input step
    if state.status = .running then
      match code[state.pc]? with
      | some (.fieldAdd _ _ _) | some (.fieldSub _ _ _) | some (.fieldMul _ _ _) => count + 1
      | _ => count
    else count) 0

/-- Exercise 14.15. A finite program computes a basis from the two input matrices.
It locates pivots by zero tests and uses one subtraction per pivot/free-column pair.
The arithmetic bound counts the operations specified in §14.2. The second bound
also counts the zero tests used to locate the pivots. -/
theorem columnNullSpaceBasis_fieldArithmeticBound :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] (m n r : ℕ) (A B : Matrix (Fin m) (Fin n) F)
        (X : Matrix (Fin m) (Fin m) F) (hX : IsUnit X) (hXA : X * A = B)
        (hrB : r ≤ m) (p : Fin r → Fin n) (hp : StrictMono p)
        (hleft : ∀ i : Fin r, ∀ j : Fin n, j.val < (p i).val → B (Fin.castLE hrB i) j = 0)
        (habove : ∀ i' i : Fin r, i'.val < i.val → B (Fin.castLE hrB i') (p i) = 0)
        (hpiv : ∀ i : Fin r, B (Fin.castLE hrB i) (p i) = 1)
        (hzero : ∀ i : Fin m, r ≤ i.val → ∀ j : Fin n, B i j = 0) (hrn : r ≤ n),
        let input : FieldRAM.Input F :=
          ⟨[m,n], ANTLocal.MatrixEncoding.entries A ++ ANTLocal.MatrixEncoding.entries B⟩
        let basis := columnNullSpaceBasisOfReducedRowEchelon A B hX hXA hrB hp hleft habove
          hpiv hzero hrn
        let output : FieldRAM.Output F :=
          ⟨[n-r,n], (List.ofFn fun q : Fin (n-r) => List.ofFn (basis q : Fin n → F)).flatten⟩
        ∃ fuel ops space,
          FieldRAM.Executes code input output fuel ops space ∧
          nullSpaceArithmeticOperations code input fuel ≤ C*r*(n-r) ∧
          ops ≤ C*(m*n+r*(n-r)) := by sorry

end Ch14
