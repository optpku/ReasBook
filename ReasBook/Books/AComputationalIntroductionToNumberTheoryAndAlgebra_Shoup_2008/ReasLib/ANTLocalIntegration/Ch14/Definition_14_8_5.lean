/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_8_5_SelfOrthogonal
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1_OrthogonalComplement

/-!
# Self-orthogonal vectors and `U ⊓ Uᗮ = ⊥`

This item records the §14.5 passage "The orthogonal complement of a subspace" that the source labels
`Definition 14.8.5`. It introduces the notion of a *self-orthogonal* (isotropic) row vector
`u ∈ F^{1×n}`, characterized by `u uᵀ = 0`, and records three facts:

* `U ⊓ Uᗮ = ⊥` holds provided `U` contains no nonzero self-orthogonal vector
  (`inf_orthogonalComplement_eq_bot_of_no_selfOrthogonal`);
* over `F = ℝ` the only self-orthogonal vector is `0`, since `u ⬝ᵥ u` is a sum of squares;
* over `F = ZMod 2` any vector with an even number of `1`-entries is self-orthogonal.

The predicate `Ch14.IsSelfOrthogonal` and its `ℝ`/`ZMod 2` examples live in the sibling module
`Ch14.Definition_14_8_5_SelfOrthogonal`; the disjointness clause is stated here because it is
phrased through `Ch14.orthogonalComplement` and `Ch14.mem_orthogonalComplement_iff`.
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- Definition 14.8.5 (1): if a subspace `U ⊆ F^{1×n}` contains no nonzero self-orthogonal vector,
then `U ⊓ Uᗮ = ⊥`, i.e. `U ∩ Uᗮ = {0}`. The hypothesis is the source's condition on `U`; the
conclusion is the standing assumption the previous paragraphs of §14.5 hinged on, feeding the
decomposition results of Exercise 14.8.1. -/
theorem inf_orthogonalComplement_eq_bot_of_no_selfOrthogonal {n : ℕ}
    {U : Submodule F (Fin n → F)} (h : ∀ u ∈ U, IsSelfOrthogonal u → u = 0) :
    U ⊓ orthogonalComplement U = ⊥ := sorry

/- Definition 14.8.5 (2): over `F = ℝ` the only self-orthogonal vector is `0`, since `u ⬝ᵥ u` is
the sum of the squares of the entries of `u`; equivalently there are no nonzero self-orthogonal
vectors over `ℝ`. Canonical reuse of the sibling declaration
`Ch14.real_isSelfOrthogonal_iff_eq_zero`. -/
#check @real_isSelfOrthogonal_iff_eq_zero

/- Definition 14.8.5 (3): over `F = ZMod 2` any vector `u` with an even number of `1`-entries is
self-orthogonal. Canonical reuse of the sibling declaration
`Ch14.zmod_two_isSelfOrthogonal_of_even_ones`. -/
#check @zmod_two_isSelfOrthogonal_of_even_ones

end Ch14

end
