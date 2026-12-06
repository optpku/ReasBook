/-
Authors: Yankun Wang
-/

module

import Init
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_7_2_LastRows
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_7_2_RowNullSpace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_8_6_RowReduction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_7_1_LeadingBasis

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F] {m n : ℕ}

/-- Definition 14.7.2 (1). In the setup `X * A = B` with `X` invertible, `B` in reduced row echelon
form, and pivot count `r = S.pivotCount`, the rows `r + 1, …, m` of `X`, i.e. the last `m - r` rows
`lastRowVec S.X S.pivotCount i`, lie in the row null space `K = rowNullSpace S.A`. -/
theorem rowNullSpace_lastRows_mem (S : RowReductionSetup F m n)
    (i : Fin (m - S.pivotCount)) :
    lastRowVec S.X S.pivotCount i ∈ rowNullSpace S.A := sorry

/-- Definition 14.7.2 (2). The last `m - r` rows `lastRowVec S.X S.pivotCount` of the invertible
row-operation matrix `X` are linearly independent, being a subfamily of the basis
`{Rowᵢ(X)}ᵢ₌₁ᵐ` of `F^{1×m}`. -/
theorem rowNullSpace_lastRows_linearIndependent (S : RowReductionSetup F m n) :
    LinearIndependent F (lastRowVec S.X S.pivotCount) := sorry

/-- Definition 14.7.2 (3). The span `K'` of the last `m - r` rows of `X` equals the row null space
`K = rowNullSpace S.A`. -/
theorem rowNullSpace_lastRows_span_eq (S : RowReductionSetup F m n) :
    Submodule.span F (Set.range (lastRowVec S.X S.pivotCount)) = rowNullSpace S.A := sorry

/-- Definition 14.7.2 (4). The vectors `{Rowᵢ(X)}_{i=r+1}^m` form a basis of the row null space
`K = rowNullSpace S.A`, with index set `Fin (m - S.pivotCount)`. -/
theorem rowNullSpace_lastRows_basis (S : RowReductionSetup F m n) :
    Nonempty (Module.Basis (Fin (m - S.pivotCount)) F (rowNullSpace S.A)) := sorry

end Ch14

end
