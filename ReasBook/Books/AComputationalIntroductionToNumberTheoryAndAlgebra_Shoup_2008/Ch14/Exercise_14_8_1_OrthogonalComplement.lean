/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The orthogonal complement of a subspace of row vectors

This module owns the construction underlying the source's §14.5 passage "The orthogonal complement
of a subspace": for a subspace `U ⊆ F^{1×n}` of row vectors over a field `F`, the *orthogonal
complement* `Uᗮ` is the subspace of all `ū` whose "inner product" `u ūᵀ` with every `u ∈ U` is zero.

Mathlib already owns the underlying notion: `LinearMap.BilinForm.orthogonal` applied to the
dot-product form `Ch14.dotProductForm` is `{x | ∀ n ∈ N, n ⬝ᵥ x = 0}`. This module specializes it
to that form, so downstream items can write `Ch14.orthogonalComplement U` while
`mem_orthogonalComplement_iff` supplies the membership algebra. It also records the two reusable
`Prop` facts that the double-complement and dimension statements need: reflexivity and
nondegeneracy of the dot-product form.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- The dot-product bilinear form on row vectors `F^{1×n}`, `u ⬝ᵥ ū`. This names the canonical
mathlib form used by the source's "inner product" and by `Ch14.orthogonalComplement`. -/
def dotProductForm (n : ℕ) : LinearMap.BilinForm F (Fin n → F) :=
  dotProductBilin F F

/-- The *orthogonal complement* `Uᗮ` of a subspace `U ⊆ F^{1×n}` of row vectors: the subspace of
all `ū` that are orthogonal to every `u ∈ U` in the sense that the inner product `u ⬝ᵥ ū` is zero.
This is mathlib's `LinearMap.BilinForm.orthogonal` for the dot-product form
`Ch14.dotProductForm n`. -/
def orthogonalComplement {n : ℕ} (U : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  LinearMap.BilinForm.orthogonal (dotProductForm n : LinearMap.BilinForm F (Fin n → F)) U

/-- Membership specification of the orthogonal complement: `ū ∈ Uᗮ` exactly when every `u ∈ U` is
orthogonal to `ū`, i.e. `u ⬝ᵥ ū = 0`. -/
theorem mem_orthogonalComplement_iff {n : ℕ} {U : Submodule F (Fin n → F)} {ū : Fin n → F} :
    ū ∈ orthogonalComplement U ↔ ∀ u ∈ U, u ⬝ᵥ ū = 0 :=
  Iff.rfl

/-- The dot-product inner product `u ⬝ᵥ ū` on row vectors is reflexive (symmetric):
`u ⬝ᵥ ū = 0 ↔ ū ⬝ᵥ u = 0`. This is the source's observation that the "inner product" is
symmetric. -/
theorem isRefl_dotProductBilin {n : ℕ} :
    (dotProductForm n : LinearMap.BilinForm F (Fin n → F)).IsRefl := sorry

/-- The dot-product inner product on row vectors is nondegenerate over a field: if `x ⬝ᵥ y = 0`
for all `y` then `x = 0` (and symmetrically). This is the condition the complement decomposition
needs. -/
theorem nondegenerate_dotProductBilin {n : ℕ} :
    (dotProductForm n : LinearMap.BilinForm F (Fin n → F)).Nondegenerate := sorry

end Ch14

end
