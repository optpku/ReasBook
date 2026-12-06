/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_Extremes

/-!
# Example 14.6.1: extreme pivot sequences

Two extreme cases of the pivot sequence of a reduced row echelon matrix: a square reduced row
echelon matrix whose pivot sequence has length `n` is the identity matrix; a matrix has the empty
pivot sequence precisely when it is the zero matrix.
-/

public section

open Ch14

namespace Ch14

universe u

/-- Example 14.6.1 (1): if `B` is an `n × n` matrix in reduced row echelon form whose pivot
sequence `l` has length `n`, then `B` is the `n × n` identity matrix. -/
theorem example_14_6_1_identity {F : Type u} [Field F] {n : ℕ} {B : Matrix (Fin n) (Fin n) F}
    {l : List ℕ} (hB : IsReducedRowEchelon B) (hl : IsPivotList B l) (hlen : l.length = n) :
    B = 1 := sorry

/-- Example 14.6.1 (2): for an `m × n` matrix `B`, the pivot sequence `l` is allowed to be empty
(i.e. `r = 0`), which occurs precisely when `B` is the zero matrix `0_F^(m × n)`. -/
theorem example_14_6_1_nil {F : Type u} [Field F] {m n : ℕ} {B : Matrix (Fin m) (Fin n) F} :
    IsPivotList B [] ↔ B = 0 := sorry

end Ch14

end
