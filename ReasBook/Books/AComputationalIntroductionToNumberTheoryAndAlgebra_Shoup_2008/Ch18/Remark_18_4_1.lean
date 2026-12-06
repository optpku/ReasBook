/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Submodule.Equiv
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_4_1

/-!
# Solving sparse linear systems (Shoup, Remark 18.4.1)

Shoup (§18.4) presents algorithms for the equation `τ γ = δ` (`AnnihilatingPolynomial.IsSolution`)
only in two special cases: `τ` is bijective, or `τ` is not bijective, `δ = 0`, and a nonzero
solution `γ` (a nonzero element of `LinearMap.ker τ`) is required. This file records that case
partition as the Prop-valued inductive `InAlgorithmCase`, together with bridges to the canonical
kernel owner and to `LinearEquiv.ofBijective`.
-/

public section

namespace AnnihilatingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- **Remark 18.4.1** (Shoup, §18.4). The two cases in which §18.4 presents algorithms for the
source equation `τ γ = δ`:

- `bijective`: `τ` is a bijective `F`-linear endomorphism of `V`;
- `nonzeroKernel`: `τ` is not bijective, `δ = 0`, and the equation `τ γ = 0` has a nonzero
  solution, i.e. `LinearMap.ker τ` contains a nonzero element. -/
inductive InAlgorithmCase (τ : V →ₗ[F] V) (δ : V) : Prop
  /-- The first case of Remark 18.4.1: `τ` is bijective. -/
  | bijective (h : Function.Bijective τ) : InAlgorithmCase τ δ
  /-- The second case of Remark 18.4.1: `τ` is not bijective, `δ = 0`, and there is a nonzero
  solution `γ` of `τ γ = 0`, equivalently a nonzero element of `LinearMap.ker τ`. -/
  | nonzeroKernel (hτ : ¬ Function.Bijective τ) (hδ : δ = 0)
      (hγ : ∃ γ, γ ≠ 0 ∧ γ ∈ LinearMap.ker τ) : InAlgorithmCase τ δ

/-- **Remark 18.4.1** (Shoup, §18.4). Characterization of the case partition: `InAlgorithmCase τ δ`
holds exactly when `τ` is bijective, or `τ` is not bijective with `δ = 0` and a nonzero element in
`LinearMap.ker τ`. -/
theorem char_bijective_or_nonzeroKernel (τ : V →ₗ[F] V) (δ : V) :
    InAlgorithmCase τ δ ↔
      Function.Bijective τ ∨
        (¬ Function.Bijective τ ∧ δ = 0 ∧ ∃ γ, γ ≠ 0 ∧ γ ∈ LinearMap.ker τ) :=
  sorry

/-- **Remark 18.4.1** (Shoup, §18.4), kernel bridge: with `δ = 0`, `γ` is a solution of the source
equation `τ γ = δ` exactly when `γ` lies in `LinearMap.ker τ`. -/
theorem isSolution_iff_mem_ker (τ : V →ₗ[F] V) (γ : V) :
    IsSolution τ 0 γ ↔ γ ∈ LinearMap.ker τ :=
  sorry

/-- The bijective branch of Remark 18.4.1 produces the canonical linear equivalence
`LinearEquiv.ofBijective τ h`, whose underlying map is `τ`. -/
noncomputable def kerSec_of_bijective (τ : V →ₗ[F] V) (h : Function.Bijective τ) : V ≃ₗ[F] V :=
  LinearEquiv.ofBijective τ h

/-- The equivalence of the bijective branch acts as `τ` on every vector. -/
theorem kerSec_of_bijective_apply (τ : V →ₗ[F] V) (h : Function.Bijective τ) (γ : V) :
    kerSec_of_bijective τ h γ = τ γ :=
  sorry

end AnnihilatingPolynomial

end
