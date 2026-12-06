/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Module.MultiplicationMap

/-!
# `c`-multiplication maps and the `R`-exponent (Example 13.3.4)

For an `R`-module `M` and `c : R`, the `c`-multiplication map `ρ : M → M`, `α ↦ c • α`, is
`R`-linear, its image is the submodule `cM` spanned by `{c • α : α ∈ M}`, and its kernel is the
submodule `M{c} = {α : M | c • α = 0}`, which is `Submodule.torsionBy R M c`. The set of `c` with
`cM = {0}` is the `R`-exponent of `M`, realized as the annihilator ideal `Module.annihilator R M`.

The reusable API lives in `ReasLib/Algebra/Module/MultiplicationMap.lean`; this file records the
source entry and checks the complete expected types.
-/

@[expose] public section

universe u v

namespace Ch13

section Module

variable {R : Type u} {M : Type v} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-
Example 13.3.4: the `c`-multiplication map on an `R`-module `M` is the `R`-linear map
`ρ : M → M`, `α ↦ c • α`.
-/
#check (LinearMap.multiplicationMap : R → M →ₗ[R] M)

#check (LinearMap.multiplicationMap_apply :
  ∀ (c : R) (α : M), LinearMap.multiplicationMap c α = c • α)

#check (LinearMap.range_multiplicationMap :
  ∀ c : R, LinearMap.range (LinearMap.multiplicationMap c) =
    Submodule.span R (Set.range fun α : M ↦ c • α))

#check (LinearMap.mem_ker_multiplicationMap_iff :
  ∀ (c : R) (α : M), α ∈ LinearMap.ker (LinearMap.multiplicationMap c) ↔ c • α = 0)

#check (LinearMap.ker_multiplicationMap :
  ∀ c : R, LinearMap.ker (LinearMap.multiplicationMap c) = Submodule.torsionBy R M c)

/-
Example 13.3.4: the `R`-exponent of `M`, the set of `c : R` with `cM = {0}`, is the annihilator
ideal `Module.annihilator R M`, which is an ideal of `R`.
-/
#check (Module.annihilator R M : Ideal R)

/-
Example 13.3.4: `c : R` lies in the `R`-exponent of `M` if and only if the image `cM` of the
`c`-multiplication map is `{0}`.
-/
#check (Module.mem_annihilator_iff_range_multiplicationMap_eq_bot R M :
  ∀ c : R, c ∈ Module.annihilator R M ↔
    LinearMap.range (LinearMap.multiplicationMap c : M →ₗ[R] M) = ⊥)

end Module

end Ch13

end
