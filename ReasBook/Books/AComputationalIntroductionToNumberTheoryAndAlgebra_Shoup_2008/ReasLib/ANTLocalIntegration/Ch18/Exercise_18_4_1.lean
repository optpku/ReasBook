/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Solving sparse linear systems (Shoup, §18.4)

Shoup (§18.4) fixes a vector space `V` of finite dimension `ℓ > 0` over a finite field `F` and
an `F`-linear map `τ : V → V`, and studies the equation

`τ(γ) = δ`

where `δ ∈ V` is given and `γ ∈ V` is sought. This file gives the source equation its named
predicates `IsSolution` and `Solvable`, the concrete data `solutionSet`, and thin bridges to
mathlib's linear-map API (`LinearMap.range`, `LinearMap.ker`, fibres of `τ`). The finite-field,
finite-dimensional setup with `0 < finrank F V` is recorded in the labeled setup theorem rather
than baked into the predicates, so the core API is usable over any `F`-vector space.
-/

public section

namespace AnnihilatingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- **Exercise 18.4.1** (Shoup, §18.4). For a fixed `F`-linear endomorphism `τ : V → V`, `γ` is a
solution of the source equation `τ(γ) = δ` exactly when `τ γ = δ`. The ambient setup of §18.4
(`F` a finite field, `V` finite dimensional with `0 < finrank F V`) is recorded separately in
`AnnihilatingPolynomial.solvable_iff_mem_range_of_finite_setup`. -/
def IsSolution (τ : V →ₗ[F] V) (δ γ : V) : Prop :=
  τ γ = δ

/-- Solvability of the source equation `τ(γ) = δ`: there exists `γ ∈ V` with `τ γ = δ`. This is
the "given `τ` and `δ`, find `γ` satisfying (18.4)" existence formulation. -/
def Solvable (τ : V →ₗ[F] V) (δ : V) : Prop :=
  ∃ γ, IsSolution τ δ γ

/-- The solution set of the source equation `τ(γ) = δ`, as the fibre `τ ⁻¹' {δ}` of `τ`. -/
def solutionSet (τ : V →ₗ[F] V) (δ : V) : Set V :=
  {γ | IsSolution τ δ γ}

/-- Membership companion of `IsSolution`: `γ` solves the source equation exactly when it lies in
`solutionSet τ δ`. -/
theorem isSolution_iff_mem_solutionSet (τ : V →ₗ[F] V) (δ γ : V) :
    IsSolution τ δ γ ↔ γ ∈ solutionSet τ δ :=
  sorry

/-- The source equation `τ(γ) = δ` is solvable exactly when `δ` lies in the range of `τ`. -/
theorem solvable_iff_mem_range (τ : V →ₗ[F] V) (δ : V) :
    Solvable τ δ ↔ δ ∈ LinearMap.range τ :=
  sorry

/-- Fibre description of the solution set: `solutionSet τ δ` is the preimage of the singleton
`{δ}` under `τ`. -/
theorem solutionSet_eq_preimage (τ : V →ₗ[F] V) (δ : V) :
    solutionSet τ δ = τ ⁻¹' {δ} :=
  sorry

/-- If `τ` is injective, then the source equation `τ(γ) = δ` has at most one solution; in
particular it is solvable for every `δ` when `τ` is a bijection of a finite-dimensional space. -/
theorem solutionSet_subsingleton_of_injective (τ : V →ₗ[F] V) (δ : V)
    (h : Function.Injective τ) :
    (solutionSet τ δ).Subsingleton :=
  sorry

/-- If `τ` is surjective, then the source equation `τ(γ) = δ` is solvable for every `δ : V`. -/
theorem exists_solution_of_surjective (τ : V →ₗ[F] V) (δ : V)
    (h : Function.Surjective τ) :
    ∃ γ, IsSolution τ δ γ :=
  sorry

/-- The solutions of `τ(γ) = δ` form a coset of the kernel: if `γ₀` is one solution, then `γ` is
a solution if and only if `γ - γ₀` lies in `LinearMap.ker τ`. -/
theorem sub_mem_ker_iff_of_isSolution (τ : V →ₗ[F] V) (δ γ₀ γ : V)
    (h : IsSolution τ δ γ₀) :
    γ - γ₀ ∈ LinearMap.ker τ ↔ IsSolution τ δ γ :=
  sorry

/-- **Exercise 18.4.1** (Shoup, §18.4 setup). Over a finite field `F` and a finite-dimensional
space `V` of dimension `ℓ = Module.finrank F V > 0`, the source equation `τ(γ) = δ` (for an
`F`-linear `τ : V → V` and `δ ∈ V`) is solvable exactly when `δ` lies in the range of `τ`. -/
theorem solvable_iff_mem_range_of_finite_setup [Fintype F] [FiniteDimensional F V]
    (ℓ : ℕ) (hℓ_finrank : Module.finrank F V = ℓ) (hℓ : 0 < ℓ) (τ : V →ₗ[F] V) (δ : V) :
    Solvable τ δ ↔ δ ∈ LinearMap.range τ :=
  sorry

end AnnihilatingPolynomial

end
