/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# `c`-multiplication maps on modules

For an `R`-module `M` and `c : R`, the `c`-multiplication map `ρ : M → M`, `α ↦ c • α`, is the
bundled `R`-linear map `LinearMap.multiplicationMap c`. Its image is the submodule
`cM = span {c • α : α ∈ M}` and its kernel is the submodule `M{c} = {α : M | c • α = 0}`,
which coincides with the torsion submodule `Submodule.torsionBy R M c`. The set of all `c` with
`cM = {0}` is the annihilator ideal `Module.annihilator R M`.
-/

@[expose] public section

universe u v

namespace LinearMap

variable {R : Type u} {M : Type v} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The `c`-multiplication map on an `R`-module `M`: the bundled `R`-linear map `M →ₗ[R] M` given
by `α ↦ c • α`, that is, the scalar-action family `LinearMap.lsmul R M c`. -/
def multiplicationMap (c : R) : M →ₗ[R] M :=
  LinearMap.lsmul R M c

/-- The `c`-multiplication map sends `α` to `c • α`. -/
theorem multiplicationMap_apply (c : R) (α : M) : multiplicationMap c α = c • α :=
  LinearMap.lsmul_apply c α

/-- The image of the `c`-multiplication map is the submodule `cM`, spanned by all scalar
multiples `c • α` of elements `α : M`. -/
theorem range_multiplicationMap (c : R) :
    LinearMap.range (multiplicationMap c) = Submodule.span R (Set.range fun α : M ↦ c • α) :=
  sorry

/-- An element `α` lies in the kernel of the `c`-multiplication map if and only if
`c • α = 0`. -/
theorem mem_ker_multiplicationMap_iff (c : R) (α : M) :
    α ∈ LinearMap.ker (multiplicationMap c) ↔ c • α = 0 :=
  sorry

/-- The kernel of the `c`-multiplication map is the torsion submodule `M{c}`, consisting of all
`α : M` with `c • α = 0`. -/
theorem ker_multiplicationMap (c : R) :
    LinearMap.ker (multiplicationMap c) = Submodule.torsionBy R M c :=
  sorry

end LinearMap

namespace Module

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An element `c : R` lies in the annihilator ideal of `M`, i.e. in the `R`-exponent of `M`, if
and only if the `c`-multiplication map has zero image. -/
theorem mem_annihilator_iff_range_multiplicationMap_eq_bot (c : R) :
    c ∈ Module.annihilator R M ↔ LinearMap.range (LinearMap.multiplicationMap c : M →ₗ[R] M) = ⊥ :=
  sorry

end Module

end
