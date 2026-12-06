/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1_OrthogonalComplement
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1

/-!
# The orthogonal complement of a subspace (Remark 14.8.2)

This remark follows the §14.5 passage "The orthogonal complement of a subspace." For a subspace
`U ⊆ F^{1×n}` of row vectors over a field `F`, the orthogonal complement `Uᗮ`
(`Ch14.orthogonalComplement U`) is *sometimes called the "orthogonal complement of `U`"*. The remark
records three facts about `Uᗮ`:

* **(a)** it is sometimes called the "orthogonal complement of `U`";
* **(b)** it is determined by the subspace `U` itself and does not depend on the particular choice
  of matrix `A` presenting `U` as a row space — already captured by
  `Ch14.orthogonalComplement_eq_of_rowSpace_eq`;
* **(c)** `(Uᗮ)ᗮ = U`, which the source derives from `U ⊆ (Uᗮ)ᗮ` together with the dimension count
  `dim_F ((Uᗮ)ᗮ) = n - dim_F (Uᗮ) = dim_F U`.

Clauses (a) and the correctness/independence statement (b) reuse the existing owner
`Ch14.orthogonalComplement` and its Exercise 14.8.1 laws; the only new companion is the
dimension-counting step `dim_F ((Uᗮ)ᗮ) = dim_F U` underlying clause (c).
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- Remark 14.8.2 (c), dimension step: the dimension count underlying `(Uᗮ)ᗮ = U`. Applying the
dimension formula `dim_F (Uᗮ) = n - dim_F U` to `Uᗮ` gives
`dim_F ((Uᗮ)ᗮ) = n - dim_F (Uᗮ) = n - (n - dim_F U) = dim_F U`, the source's
`dim_F ((Uᗮ)ᗮ) = n - dim_F (Uᗮ) = dim_F U`. This is the second ingredient of the source's
derivation of `(Uᗮ)ᗮ = U` (the first being `U ⊆ (Uᗮ)ᗮ`, `Ch14.le_doubleOrthogonalComplement`). -/
theorem finrank_doubleOrthogonalComplement {n : ℕ} (U : Submodule F (Fin n → F)) :
    Module.finrank F (orthogonalComplement (orthogonalComplement U)) = Module.finrank F U := sorry

-- Remark 14.8.2 (a),(b),(c): canonical reuse of the existing owner and its laws.
-- (a) The naming convention "orthogonal complement of `U`" is the owner itself.
#check @Ch14.orthogonalComplement
#check @Ch14.mem_orthogonalComplement_iff
-- (b) `Uᗮ` is determined by `U` and independent of the presenting matrix `A`.
#check @Ch14.orthogonalComplement_eq_of_rowSpace_eq
-- (c) `U ⊆ (Uᗮ)ᗮ` and the conclusion `(Uᗮ)ᗮ = U`.
#check @Ch14.le_doubleOrthogonalComplement
#check @Ch14.doubleOrthogonalComplement
-- (c) The intermediate dimension formula `dim_F (Uᗮ) = n - dim_F U`.
#check @Ch14.finrank_dotProductForm_orthogonal
-- Mathlib anchors: the general bilinear-form orthogonal owner behind the dot-product instance.
#check @LinearMap.BilinForm.orthogonal_orthogonal
#check @LinearMap.BilinForm.le_orthogonal_orthogonal
#check @LinearMap.BilinForm.finrank_orthogonal

end Ch14

end
