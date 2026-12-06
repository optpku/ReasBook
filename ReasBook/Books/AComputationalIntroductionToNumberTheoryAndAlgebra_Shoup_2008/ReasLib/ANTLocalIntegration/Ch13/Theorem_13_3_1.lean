/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Module.Submodule.Ker

/-!
# Theorem 13.3.1: images and preimages of submodules

Shoup, Theorem 13.3.1. Let `ρ : M →ₗ[R] M'` be an `R`-linear map. In the Lean statement `ρ` is the
bundled linear map `M →ₗ[R] M'`, and `Im ρ`, `Ker ρ` are the canonical owners `LinearMap.range ρ`
and `LinearMap.ker ρ`.

- (i) for every submodule `N` of `M`, `ρ(N)` is a submodule of `M'`; in particular (setting
  `N := ⊤`), `Im ρ` is a submodule of `M'`. The image `ρ(N)` is the bundled submodule
  `Submodule.map ρ N`, with underlying set `ρ '' N` by `Submodule.map_coe`.
- (ii) for every submodule `N'` of `M'`, `ρ⁻¹(N')` is a submodule of `M`; in particular (setting
  `N' := ⊥`, the zero submodule), `Ker ρ` is a submodule of `M`. The preimage is the bundled
  submodule `Submodule.comap ρ N'`, with underlying set `ρ ⁻¹' N'` by `Submodule.comap_coe`.
  (The source text writes "submodule of `M'`" here; that is a typo for `M`.)

Since the owners already return `Submodule` values, no new declaration is needed; the checks below
record the canonical API together with the "in particular" identifications.
-/

universe u v w

variable {R : Type u} {M : Type v} {M' : Type w}
variable [Semiring R] [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M']

/-! Theorem 13.3.1: `Submodule.map` sends a submodule `N ≤ M` to a submodule of `M'` whose
underlying set is `ρ '' N`. -/
#check @Submodule.map
#check @Submodule.map_coe

/-! Theorem 13.3.1 (i), in particular: the image `Im ρ = range ρ` is `map ρ ⊤`, a submodule of
`M'`. -/
#check @LinearMap.range_eq_map
#check @LinearMap.range

/-! Theorem 13.3.1 (ii): `Submodule.comap` sends a submodule `N' ≤ M'` to a submodule of `M`
whose underlying set is `ρ ⁻¹' N'`. -/
#check @Submodule.comap
#check @Submodule.comap_coe

/-! Theorem 13.3.1 (ii), in particular: `Ker ρ` is a submodule of `M`, characterized by
`y ∈ ker ρ ↔ ρ y = 0`. -/
#check @LinearMap.ker
#check @LinearMap.mem_ker

/-- The printed part (ii) has M′ in the preimage sentence; the preimage lies in M. -/
public theorem moduleMap_preimage_submodule (ρ : M →ₗ[R] M') (N : Submodule R M') :
    ∃ P : Submodule R M, (P : Set M) = ρ ⁻¹' (N : Set M') :=
  ⟨N.comap ρ, rfl⟩
