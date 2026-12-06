/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Theorem_13_3_8_Map
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Theorem 13.3.8: `Hom_R(M, M')` is a submodule of `Map(M, M')`

Shoup, Theorem 13.12 (labelled as Theorem 13.3.8 in the item numbering; the published statement
writes `ℝ` where the coefficient ring `R` is meant): let `M` and `M'` be `R`-modules, and consider
the `R`-module `Map(M, M')` of functions `M → M'` (Shoup, Example 13.10). Then

  `Hom_R(M, M') := {σ ∈ Map(M, M') : σ is an R-linear map}`

is a submodule of `Map(M, M')`.

In Lean, `Map(M, M')` is the function type `M → M'` with mathlib's canonical pointwise
`Module R` instance, and the source's `Hom_R(M, M')` is the submodule `linearMapSubmodule` below,
whose carrier is exactly `{σ : M → M' | IsLinearMap R σ}`, as recorded by
`mem_linearMapSubmodule_iff`, and which is identified with the bundled linear maps
`M →ₗ[R] M'` by the `R`-linear equivalence `linearMapSubmoduleEquiv`, whose forward and forward and inverse
halves are `linearMapSubmoduleToLinearMap` and `linearMapSubmoduleOfLinearMap`. The reusable
foundation is the sibling module `Ch13.Theorem_13_3_8_Map`, which owns the pointwise value rules
for `Map(M, M')` and for bundled `M →ₗ[R] M'`; the submodule's own pointwise laws follow from the
`Submodule.coe_*` APIs instead.
-/

public section

universe u v w

namespace LinearMap

variable {R : Type u} {M : Type v} {M' : Type w}
variable [CommSemiring R] [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M']

/-- Theorem 13.3.8: for `R`-modules `M` and `M'`, the set
`Hom_R(M, M') = {σ ∈ Map(M, M') : σ is an R-linear map}` is a submodule of the `R`-module
`Map(M, M')` of all functions `M → M'`. Its carrier is exactly the set of functions satisfying
`IsLinearMap R`, i.e. `{σ : M → M' | IsLinearMap R σ}`. -/
def linearMapSubmodule : Submodule R (M → M') where
  carrier := {σ : M → M' | IsLinearMap R σ}
  zero_mem' := sorry
  add_mem' := sorry
  smul_mem' := sorry

/-- Membership specification for the submodule of `R`-linear functions: the set `Hom_R(M, M')` is exactly the subset of
`Map(M, M')` consisting of the functions `σ : M → M'` with `IsLinearMap R σ`. -/
theorem mem_linearMapSubmodule_iff (σ : M → M') :
    σ ∈ (LinearMap.linearMapSubmodule : Submodule R (M → M')) ↔ IsLinearMap R σ :=
  sorry

/-- Elimination form for membership: every `σ ∈ Hom_R(M, M')` is an `R`-linear map. -/
theorem isLinearMap_of_mem {σ : M → M'}
    (h : σ ∈ (LinearMap.linearMapSubmodule : Submodule R (M → M'))) : IsLinearMap R σ :=
  sorry

/-- The canonical map from `Hom_R(M, M')` to bundled `R`-linear maps `M →ₗ[R] M'`, sending a
linear function `σ` to `IsLinearMap.mk' σ` with the same underlying function. -/
def linearMapSubmoduleToLinearMap :
    (LinearMap.linearMapSubmodule : Submodule R (M → M')) →ₗ[R] (M →ₗ[R] M') where
  toFun σ := IsLinearMap.mk' (σ : M → M') (isLinearMap_of_mem σ.2)
  map_add' := sorry
  map_smul' := sorry

/-- The map `Hom_R(M, M') → M →ₗ[R] M'` preserves the underlying function of a linear map. -/
theorem linearMapSubmoduleToLinearMap_apply_coe
    (σ : LinearMap.linearMapSubmodule) :
    ((linearMapSubmoduleToLinearMap σ : M →ₗ[R] M') : M → M') = (σ : M → M') :=
  sorry

/-- The comparison map from bundled `R`-linear maps `M →ₗ[R] M'` to `Hom_R(M, M')`, given by the
`IsLinearMap` predicate enjoyed by every bundled linear map. -/
def linearMapSubmoduleOfLinearMap :
    (M →ₗ[R] M') →ₗ[R] (LinearMap.linearMapSubmodule : Submodule R (M → M')) where
  toFun f := ⟨(f : M → M'), ⟨fun x y ↦ map_add f x y, fun c x ↦ map_smul f c x⟩⟩
  map_add' := sorry
  map_smul' := sorry

/-- The inclusion `Hom_R(M, M') →ₗ[R] Map(M, M')` of the Theorem 13.3.8 submodule into the
ambient `R`-module of all functions. -/
def subtype_linearMapSubmodule :
    (LinearMap.linearMapSubmodule : Submodule R (M → M')) →ₗ[R] (M → M') :=
  Submodule.subtype _

/-- The underlying-function identity behind the inverse law of the comparison equivalence: the
forward half is the identity on underlying functions, and a bundled linear map is determined by
its underlying function. -/
theorem linearMapSubmoduleEquiv_right_inv (f : M →ₗ[R] M') :
    linearMapSubmoduleToLinearMap
        (linearMapSubmoduleOfLinearMap f : LinearMap.linearMapSubmodule) = f :=
  sorry

/-- Comparison with bundled linear maps: `Hom_R(M, M')` is `R`-linearly equivalent to the bundled
`R`-linear maps `M →ₗ[R] M'`, with forward half `linearMapSubmoduleToLinearMap` and inverse half
`linearMapSubmoduleOfLinearMap`; the inverse of this equivalence is `LinearEquiv.symm`. Both
halves are the identity on underlying functions. -/
def linearMapSubmoduleEquiv :
    (LinearMap.linearMapSubmodule : Submodule R (M → M')) ≃ₗ[R] (M →ₗ[R] M') :=
  LinearEquiv.ofLinear linearMapSubmoduleToLinearMap linearMapSubmoduleOfLinearMap
    (LinearMap.ext fun f ↦ linearMapSubmoduleEquiv_right_inv f)
    (LinearMap.ext fun σ ↦ Subtype.ext (linearMapSubmoduleToLinearMap_apply_coe σ))

/-- The comparison equivalence `Hom_R(M, M') ≃ₗ[R] (M →ₗ[R] M')` has forward map
`linearMapSubmoduleToLinearMap`, hence the same underlying function as its argument. -/
theorem linearMapSubmoduleEquiv_apply_coe
    (σ : (LinearMap.linearMapSubmodule : Submodule R (M → M'))) :
    ((linearMapSubmoduleEquiv σ : M →ₗ[R] M') : M → M') = (σ : M → M') :=
  sorry

/-- The comparison equivalence `Hom_R(M, M') ≃ₗ[R] (M →ₗ[R] M')` acts on functions as the
identity map, i.e. `(linearMapSubmoduleEquiv σ) x = σ x`. -/
theorem linearMapSubmoduleEquiv_apply
    (σ : (LinearMap.linearMapSubmodule : Submodule R (M → M'))) (x : M) :
    (linearMapSubmoduleEquiv σ) x = (σ : M → M') x :=
  sorry

end LinearMap

end

#check @IsLinearMap.mk'
-- Source-facing declarations owned by this item, with their canonical bridges:
-- the submodule `Hom_R(M, M') ≤ Map(M, M')`, its membership characterization, the linear
-- equivalence with bundled `R`-linear maps together with its forward and inverse halves and
-- their underlying-function value lemmas, and the inclusion into `Map(M, M')`.
#check LinearMap.linearMapSubmodule
#check LinearMap.isLinearMap_of_mem
#check LinearMap.mem_linearMapSubmodule_iff
#check LinearMap.linearMapSubmoduleToLinearMap
#check LinearMap.linearMapSubmoduleOfLinearMap
#check LinearMap.linearMapSubmoduleEquiv_right_inv
#check LinearMap.linearMapSubmoduleEquiv
#check LinearMap.linearMapSubmoduleEquiv_apply_coe
#check LinearMap.linearMapSubmoduleEquiv_apply
#check LinearMap.subtype_linearMapSubmodule
-- Foundation value rules owned by `Ch13.Theorem_13_3_8_Map`.
#check @LinearMap.map_smul_apply
#check @LinearMap.map_add_apply
#check @LinearMap.map_coe_add
#check @LinearMap.map_coe_smul
