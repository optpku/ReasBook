/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# The summation map out of a product of submodules

For a semiring `R`, an `R`-module `M`, and a finite family of submodules `A i ≤ M`, the summation
map

  `ρ : (∀ i, A i) →ₗ[R] M,   c ↦ ∑ i, (c i : M)`

sends a tuple of elements of the submodules to the sum of its components. It is `R`-linear and its
range is the submodule sum `⨆ i, A i`. Taking a finite index type `ι = Fin n` recovers the
`n`-fold product and sum statements about `A 0 × ⋯ × A (n - 1)` and `A 0 + ⋯ + A (n - 1)`.
-/

public section

universe u v w v'

namespace LinearMap

variable {R : Type u} {ι : Type v} {M : Type w}
variable [Semiring R] [AddCommMonoid M] [Module R M]

/-- The `R`-linear summation map `(∀ i, A i) →ₗ[R] M` sending a tuple of submodule elements to the
finite sum of its components, `c ↦ ∑ i, (c i : M)`. It is the finite sum of the component
inclusions `(A i).subtype` composed with the coordinate projections `Pi.proj i`. -/
noncomputable def piSum (A : ι → Submodule R M) [Fintype ι] : (∀ i, A i) →ₗ[R] M :=
  ∑ i, (A i).subtype.comp (LinearMap.proj (φ := fun i ↦ A i) i)

/-- The summation map evaluated on a tuple is the finite sum of the components,
`piSum A c = ∑ i, (c i : M)`. -/
theorem piSum_apply (A : ι → Submodule R M) [Fintype ι] (c : ∀ i, A i) :
    piSum A c = ∑ i, (c i : M) :=
  sorry

/-- The range of the summation map is the submodule sum, `range (piSum A) = ⨆ i, A i`. -/
theorem range_piSum (A : ι → Submodule R M) [Fintype ι] :
    range (piSum A) = ⨆ i, A i :=
  sorry

/-- The summation map on a tuple supported at a single coordinate `i` with value `x : A i` returns
`x` itself, `piSum A (Pi.single i x) = (x : M)`. -/
theorem piSum_apply_single (A : ι → Submodule R M) [Fintype ι] [DecidableEq ι] (i : ι)
    (x : A i) : piSum A (Pi.single i x) = (x : M) :=
  sorry

/-- Reindexing the family of submodules along an equivalence `e : ι' ≃ ι` preserves the range of
the summation map, `range (piSum (A ∘ e)) = ⨆ i, A i`. -/
theorem range_piSum_comp_equiv {ι' : Type v'} (A : ι → Submodule R M) (e : ι' ≃ ι)
    [Fintype ι'] : range (piSum (A ∘ e)) = ⨆ i, A i :=
  sorry

end LinearMap

end
