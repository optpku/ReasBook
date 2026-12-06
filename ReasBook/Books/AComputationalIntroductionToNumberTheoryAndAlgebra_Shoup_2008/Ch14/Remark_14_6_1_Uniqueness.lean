/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_PivotList

/-!
# Uniqueness of the pivot sequence

The pivot sequence of a matrix `B` in reduced row echelon form is uniquely determined
(source, Remark 14.6.1).
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F]
variable {m n : ℕ}

/-- The pivot sequence is uniquely determined: if `l` and `l'` are both pivot sequences of `B` in
reduced row echelon form, then `l' = l`. -/
theorem isPivotList_unique {B : Matrix (Fin m) (Fin n) F} {l l' : List ℕ}
    (hB : IsReducedRowEchelon B) (hl : IsPivotList B l) (hl' : IsPivotList B l') :
    l' = l := sorry

/-- A pivot sequence is uniquely determined by the matrix: equivalently, if `l` and `l'` are
both pivot sequences of `B`, then `l = l'`. -/
theorem isPivotList_eq_of_isPivotList {B : Matrix (Fin m) (Fin n) F} {l l' : List ℕ}
    (hl : IsPivotList B l) (hl' : IsPivotList B l') : l = l' := sorry

/-- Existence and uniqueness of the pivot sequence for a matrix in reduced row echelon form. -/
theorem existsUnique_isPivotList {B : Matrix (Fin m) (Fin n) F} (hB : IsReducedRowEchelon B) :
    ∃! l : List ℕ, IsPivotList B l := sorry

end Ch14

end
