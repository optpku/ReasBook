/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Exercise 13.3.3: an `R`-linear map commutes with scalar multiplication

Shoup, Exercise 13.3.3 (section 13.3, printed in the text as Exercise 13.6): if `ρ : M → M′` is
an `R`-linear map of `R`-modules and `c : R`, then `ρ(cM) = cρ(M)`.

In the chapter `cM := {c α | α ∈ M}`, the image of the multiplication map `fun m ↦ c • m`,
which is the submodule `Ideal.span {c} • M` (and specializes to `c • ⊤` for an `R`-module in the
commutative case, `Submodule.ideal_span_singleton_smul`). Since `Ideal.span {c}` is an ideal, the
law `(I • N).map f = I • N.map f` (`Submodule.map_smul''`) holds for an arbitrary semiring, so the
main statement below is phrased with an explicit singleton ideal and applies verbatim to `cM`
with `N = ⊤`. The literal pointwise form `(c • N).map f = c • N.map f` is the locale-gated
analogue `Submodule.map_pointwise_smul` for commutative semirings.
-/

universe u v w

namespace Submodule

public section

variable {R : Type u} {M : Type v} {M' : Type w}
variable [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']

/-- Exercise 13.3.3: for an `R`-linear map `ρ : M →ₗ[R] M′` and `c : R`, the image of the
scaled submodule `cN = Ideal.span {c} • N` under `ρ` is the scaled image `c ρ(N)`:
`(Ideal.span {c} • N).map ρ = Ideal.span {c} • N.map ρ`. Taking `N = ⊤` gives the source's
`ρ (cM) = c ρ(M)`. -/
theorem scalarImage_map (ρ : M →ₗ[R] M') (c : R) (N : Submodule R M) :
    (Ideal.span {c} • N).map ρ = Ideal.span {c} • N.map ρ :=
  sorry

/-- Exercise 13.3.3, whole-module form: for an `R`-linear map `ρ : M →ₗ[R] M′` and `c : R`, the
image of `cM = Ideal.span {c} • ⊤` is the scaled whole image `c ρ(M)`. -/
theorem scalarImage_top_map (ρ : M →ₗ[R] M') (c : R) :
    (Ideal.span {c} • (⊤ : Submodule R M)).map ρ = Ideal.span {c} • LinearMap.range ρ :=
  sorry

end

end Submodule

/-!
Canonical owners underlying this item: `Submodule.map_smul''` is the ideal-action version of the
main law, `Submodule.ideal_span_singleton_smul` converts the singleton ideal action to the
pointwise `c • N`, and `LinearMap.map_smul` is the memberwise calculator `ρ (c • m) = c • ρ m`.
-/

#check @Submodule.map_smul''
#check @Submodule.ideal_span_singleton_smul
#check @Submodule.map_pointwise_smul
#check @LinearMap.map_smul
#check Submodule.scalarImage_map
#check Submodule.scalarImage_top_map
