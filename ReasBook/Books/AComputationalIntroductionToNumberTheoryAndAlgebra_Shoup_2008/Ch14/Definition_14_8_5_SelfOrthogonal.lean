/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1_OrthogonalComplement

/-!
# Self-orthogonal (isotropic) row vectors for the dot-product form

This module owns the notion underlying the §14.5 passage "The orthogonal complement of a subspace":
a row vector `u ∈ F^{1×n}` is *self-orthogonal* when its "inner product" `u uᵀ` — realized as
mathlib's `dotProduct u u` — is zero.

The predicate `Ch14.IsSelfOrthogonal` is the source's `u uᵀ = 0`. It is deliberately stated over
the concrete row-vector carrier `Fin n → F` for the dot-product form `dotProductBilin`, matching the
`Ch14.orthogonalComplement` owner of Exercise 14.8.1. The two standard examples the source records
are exposed here: over `ℝ` there are no nonzero self-orthogonal vectors
(`real_isSelfOrthogonal_iff_eq_zero`), while over `ZMod 2` any vector with an even number of
`1`-entries is self-orthogonal (`zmod_two_isSelfOrthogonal_of_even_ones`). The disjointness
statement `U ⊓ Uᗮ = ⊥` for subspaces free of nonzero self-orthogonal vectors lives in the
source-facing item file `Ch14/Definition_14_8_5.lean`.
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- A row vector `u ∈ F^{1×n}` is *self-orthogonal* for the dot-product form when its "inner
product" `u uᵀ` vanishes, i.e. `u ⬝ᵥ u = 0`. Over a field admitting such nonzero vectors the
dot-product form is degenerate (for instance `F = ZMod 2` with `u` having an even number of
`1`-entries). -/
def IsSelfOrthogonal {n : ℕ} (u : Fin n → F) : Prop :=
  u ⬝ᵥ u = 0

/-- Unfolding specification of `IsSelfOrthogonal`: a vector is self-orthogonal exactly when its
dot product with itself is zero. -/
theorem isSelfOrthogonal_iff {n : ℕ} (u : Fin n → F) :
    IsSelfOrthogonal u ↔ u ⬝ᵥ u = 0 :=
  Iff.rfl

/-- The zero vector is self-orthogonal; this is the normal-form witness that `IsSelfOrthogonal` is
never vacuous. -/
theorem isSelfOrthogonal_zero {n : ℕ} : IsSelfOrthogonal (0 : Fin n → F) := sorry

/-- Over the field `ℝ` of real numbers the only self-orthogonal vector is the zero vector, because
`u ⬝ᵥ u` is the sum of the squares of the entries of `u`. This is the source's observation that
"there are no non-zero self-orthogonal vectors" over `ℝ`. -/
theorem real_isSelfOrthogonal_iff_eq_zero {n : ℕ} (u : Fin n → ℝ) :
    IsSelfOrthogonal u ↔ u = 0 := sorry

/-- Over `F = ZMod 2` any row vector with a even number of `1`-entries is self-orthogonal: the sum
of the squares of the entries reduces to the number of `1`-entries modulo `2`, which is `0`. -/
theorem zmod_two_isSelfOrthogonal_of_even_ones {n : ℕ} (u : Fin n → ZMod 2)
    (h : (Finset.univ.filter (fun i => u i = 1)).card % 2 = 0) :
    IsSelfOrthogonal u := sorry

end Ch14

end
