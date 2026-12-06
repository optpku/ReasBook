/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1_OrthogonalComplement
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Theorem_13_3_7_InternalDirectSum
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Order.CompleteLattice.Basic

/-!
# The orthogonal complement of a subspace (Proposition 14.8.2)

For a subspace `U ⊆ F^{1×n}` of row vectors over a field `F`, this item records two consequences
of the §14.5 passage "The orthogonal complement of a subspace":

* the dimension chain `dim_F ((Uᗮ)ᗮ) = n - dim_F (Uᗮ) = dim_F U`;
* if `U ∩ Uᗮ = {0}`, then by Theorem 13.11 there is an isomorphism
  `(U × Uᗮ) ≃ₗ[F] F^{1×n}` (hence `U + Uᗮ = F^{1×n}`).

The orthogonal complement owner `Ch14.orthogonalComplement` and the laws of Exercise 14.8.1 are
reused; this module only adds the two source-facing statements.
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- Proposition 14.8.2 (1): the dimension chain of the §14.5 passage "The orthogonal complement of
a subspace", `dim_F ((Uᗮ)ᗮ) = n - dim_F (Uᗮ) = dim_F U` for a subspace `U ⊆ F^{1×n}`; this is the
first equality, the second being `Ch14.finrank_doubleOrthogonalComplement`. -/
theorem finrank_doubleOrthogonalComplement_eq_sub {n : ℕ} (U : Submodule F (Fin n → F)) :
    Module.finrank F (orthogonalComplement (orthogonalComplement U)) =
      n - Module.finrank F (orthogonalComplement U) := sorry

/-- The §14.5 passage, second statement (item label Proposition 14.8.2, clause (2)): if
`U ∩ Uᗮ = {0}`, then by Theorem 13.11 there is an isomorphism of
`U × Uᗮ` with `U + Uᗮ = F^{1×n}`; since `U × Uᗮ` has dimension `n`, this gives
`U + Uᗮ = F^{1×n}`. -/
theorem orthogonalComplement_internalDirectSum {n : ℕ} (U : Submodule F (Fin n → F))
    (h : U ⊓ orthogonalComplement U = ⊥) :
    Nonempty ((U × orthogonalComplement U) ≃ₗ[F] (Fin n → F)) := sorry

/-- Sum form bridge of Proposition 14.8.2 (2): the codomain of the Theorem 13.11 isomorphism for
`U × Uᗮ` is the whole space, so `U + Uᗮ = F^{1×n}`. -/
theorem orthogonalComplement_sup_eq_top_of_inf {n : ℕ} (U : Submodule F (Fin n → F))
    (h : U ⊓ orthogonalComplement U = ⊥) : U ⊔ orthogonalComplement U = ⊤ := sorry

end Ch14

end
