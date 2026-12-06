/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1_OrthogonalComplement
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1_ColumnNullSpace

/-!
# The orthogonal complement of a subspace (Exercise 14.8.1)

This item records the §14.5 passage "The orthogonal complement of a subspace." For an `m × n`
matrix `A` over a field `F`, its *column null space* is `{z ∈ F^{n×1} : A z = 0}`, namely
`Ch14.columnNullSpace A = LinearMap.ker A.mulVecLin`. Let `U = rowSpan A ⊆ F^{1×n}` be the row
space of `A`, the span of the rows of `A`, of dimension `r = Matrix.rank A`. The *orthogonal
complement* `Uᗮ ⊆ F^{1×n}` is the set of row vectors `ū` whose transpose `ūᵀ` lies in the column
null space of `A`, i.e. those with `u ⬝ᵥ ū = 0` for every `u ∈ U`, and is a subspace of dimension
`n - r`. This is mathlib's `LinearMap.BilinForm.orthogonal` for the dot-product form, named
`Ch14.orthogonalComplement U`; it depends on `U` alone and not on `A`.

The passage then states `dim_F Uᗮ = n - dim_F U`; `U ⊆ (Uᗮ)ᗮ` and `(Uᗮ)ᗮ = U`; and: if
`U ⊓ Uᗮ = ⊥` then `U ⊔ Uᗮ = ⊤ = F^{1×n}`, so every vector has a unique expression `u + ū` with
`u ∈ U`, `ū ∈ Uᗮ`. Finally the disjointness hypothesis is not automatic over an arbitrary field:
over `ℝ` no nonzero vector is self-orthogonal (`u ⬝ᵥ u` is a sum of squares), whereas over
`ZMod 2` every vector with an even number of `1`-entries is self-orthogonal.

The row-space dimensions (`dim_F U = r` and `dim_F Uᗮ = n - r` for `U = rowSpan A`) are owned by
Definition 14.8.4, which imports this file, so they are not restated here. The generic dimension,
inclusion and double-complement entries carry the explicit nondegeneracy/reflexivity hypotheses of
the dot-product form that mathlib's bilinear-form API requires; the decomposition entries carry
only the disjointness hypothesis the source assumes.

The meta label `Exercise 14.8.1` is the pipeline's deterministic label; the corresponding source
passage is the §14.5 subsection "The orthogonal complement of a subspace".
-/

public section

namespace Ch14

open Matrix

universe u

variable {F : Type u} [Field F]

/-- The row space of `A` as a subspace of `F^{1×n}`: the span of the rows of `A`. This is the
source's `U ⊆ F^{1×n}`; `Ch14.rowSpace` (Definition 14.8.4) is the same subspace, owned by an item
that imports this file, so it is stated here directly to keep the import direction acyclic. -/
def rowSpan {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range A.row)

/-- The orthogonal complement of a subspace only depends on the subspace itself: if `U = V` then
`Uᗮ = Vᗮ`. This is the source's observation that `Uᗮ` is determined by `U`. -/
theorem orthogonalComplement_congr {n : ℕ} {U V : Submodule F (Fin n → F)}
    (h : U = V) :
    orthogonalComplement U = orthogonalComplement V := sorry

/-- Exercise 14.8.1 (1): the column null space of `A` has dimension `n - r`, where
`r = Matrix.rank A`. -/
theorem finrank_columnNullSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    Module.finrank F (columnNullSpace A) = n - Matrix.rank A := sorry

/-- Exercise 14.8.1 (2): the transpose bridge. A row vector `ū` lies in the orthogonal complement
of the row space `U = rowSpan A` of `A` exactly when `ūᵀ` belongs to the column null space of `A`,
i.e. `A *ᵥ ū = 0`. -/
theorem mem_orthogonalComplement_rowSpan_iff_mulVec_eq_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (ū : Fin n → F) :
    ū ∈ orthogonalComplement (rowSpan A) ↔ A *ᵥ ū = 0 := sorry

/-- Exercise 14.8.1 (3): `Uᗮ` consists precisely of the row vectors `ū` orthogonal to every `u ∈ U`
in the sense that the "inner product" `u ⬝ᵥ ū` is zero. -/
theorem mem_orthogonalComplement_rowSpan_iff_dotProduct_eq_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (ū : Fin n → F) :
    ū ∈ orthogonalComplement (rowSpan A) ↔ ∀ u ∈ rowSpan A, u ⬝ᵥ ū = 0 := sorry

/-- Exercise 14.8.1 (4): `Uᗮ` is determined by the subspace `U` itself and does not depend on the
particular choice of matrix `A`: if `U = rowSpan A`, then `Uᗮ` is the orthogonal complement of that
row space. -/
theorem orthogonalComplement_eq_of_rowSpan_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (U : Submodule F (Fin n → F)) (h : rowSpan A = U) :
    orthogonalComplement (rowSpan A) = orthogonalComplement U := sorry

/-- Compatibility spelling used by the original chapter's read-only Remark
14.8.2. The row-space owner here is `rowSpan`, keeping imports acyclic. -/
theorem orthogonalComplement_eq_of_rowSpace_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (U : Submodule F (Fin n → F)) (h : rowSpan A=U) :
    orthogonalComplement (rowSpan A)=orthogonalComplement U :=
  orthogonalComplement_eq_of_rowSpan_eq A U h

/-- Exercise 14.8.1 (5): the generic dimension formula for the orthogonal complement of a subspace
`U ⊆ F^{1×n}`, `dim_F Uᗮ = n - dim_F U`, stated for the nondegenerate dot-product form. -/
theorem finrank_dotProductForm_orthogonal {n : ℕ}
    (U : Submodule F (Fin n → F)) :
    Module.finrank F (orthogonalComplement U) = n - Module.finrank F U := sorry

/-- Exercise 14.8.1 (6): the subspace inclusion half of the double-complement argument,
`U ⊆ (Uᗮ)ᗮ`, following from symmetry (reflexivity) of the dot product: if `u ∈ U` and
`ū ∈ Uᗮ` then `u ⬝ᵥ ū = 0`, hence `ū ⬝ᵥ u = 0`, so `u` is orthogonal to all of `Uᗮ`. -/
theorem le_doubleOrthogonalComplement {n : ℕ} (U : Submodule F (Fin n → F))
    :
    U ≤ orthogonalComplement (orthogonalComplement U) := sorry

/-- Exercise 14.8.1 (7): `(Uᗮ)ᗮ = U`. The source derives this from the dimension count
`dim_F (Uᗮ)ᗮ = n - dim_F Uᗮ = dim_F U` together with `U ⊆ (Uᗮ)ᗮ`. Nondegeneracy of the
dot-product form is needed for the double-orthogonal law of a bilinear form; over a degenerate
form the identity can fail. -/
theorem doubleOrthogonalComplement {n : ℕ} (U : Submodule F (Fin n → F)) :
    orthogonalComplement (orthogonalComplement U) = U := sorry

/-- Exercise 14.8.1 (8): bilinear-form companion of (7), `(Uᗮ)ᗮ = U` for a nondegenerate reflexive
bilinear form `B` on `F^{1×n}`, the layer at which mathlib's double-orthogonal law lives. -/
theorem bilinForm_orthogonal_orthogonal {n : ℕ}
    (B : LinearMap.BilinForm F (Fin n → F)) (hB : B.Nondegenerate) (hR : B.IsRefl)
    (U : Submodule F (Fin n → F)) : B.orthogonal (B.orthogonal U) = U := sorry

/-- Exercise 14.8.1 (9): if `U ∩ Uᗮ = {0}`, then `U + Uᗮ = F^{1×n}`, i.e. `U` and `Uᗮ` are
complementary subspaces. The disjointness hypothesis is not automatic over an arbitrary field:
over `ZMod 2` a nonzero self-orthogonal vector of `U` lies in `Uᗮ` too (Definition 14.8.5), while
over `ℝ` it always holds. -/
theorem orthogonalComplement_isCompl {n : ℕ} (U : Submodule F (Fin n → F))
    (h : U ⊓ orthogonalComplement U = ⊥) : IsCompl U (orthogonalComplement U) := sorry

/-- Exercise 14.8.1 (10): if `U ∩ Uᗮ = {0}`, then every vector of `F^{1×n}` can be expressed
uniquely as `u + ū` with `u ∈ U` and `ū ∈ Uᗮ`. -/
theorem existsUnique_decomposition {n : ℕ} (U : Submodule F (Fin n → F))
    (h : U ⊓ orthogonalComplement U = ⊥) (x : Fin n → F) :
    ∃! p : U × orthogonalComplement U, (p.1 : Fin n → F) + (p.2 : Fin n → F) = x := sorry

/-- Exercise 14.8.1 (11): if `F` is the field of real numbers, there are no nonzero self-orthogonal
vectors, since `u ⬝ᵥ u` is the sum of the squares of the entries of `u`. -/
theorem real_dotProduct_self_eq_zero_iff {n : ℕ} (u : Fin n → ℝ) :
    u ⬝ᵥ u = 0 ↔ u = 0 := sorry

/-- The binary-field example in the closing paragraph. -/
theorem zmod_two_self_orthogonal {n : ℕ} (v : Fin n → ZMod 2) :
    v ⬝ᵥ v = 0 ↔ Even (Finset.univ.filter (fun i => v i = 1)).card := by sorry

end Ch14

end
