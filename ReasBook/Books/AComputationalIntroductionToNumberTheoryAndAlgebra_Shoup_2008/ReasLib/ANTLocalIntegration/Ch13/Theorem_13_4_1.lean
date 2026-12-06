/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.Fintype.Basic

/-!
# The coefficient isomorphism of a basis (Theorem 13.4.1)

Shoup, §13.4 "Linear independence and bases", **Theorem 13.4.1** (printed as Theorem 13.14):
if `{α_i}_{i = 1}^n` is a basis for an `R`-module `M`, then the coefficient map
`ε : R^n → M`, `(c_1, …, c_n) ↦ c_1 α_1 + ⋯ + c_n α_n`, is an `R`-module isomorphism, and every
element of `M` has a unique expression as such a linear combination.

The canonical owner is `Module.Basis.equivFun : M ≃ₗ[R] (ι → R)`, whose inverse computes as
`(b.equivFun).symm c = ∑ i, c i • b i`. The source's forward map `ε` is therefore named as
`Module.Basis.basisCoefficientEquiv b := b.equivFun.symm`, and the unique-representation clause
is stated separately below.
-/

public section

universe u v

variable {R : Type u} {M : Type v}
variable [Semiring R] [AddCommMonoid M] [Module R M]

namespace Module.Basis

/-- The source-oriented coefficient map `ε : (Fin n → R) → M` of a basis `b` of `M`, sending
`c` to `∑ i, c i • b i`. It is the inverse of the canonical coordinate map `b.equivFun`. -/
noncomputable def basisCoefficientEquiv (b : Module.Basis (Fin n) R M) :
    (Fin n → R) ≃ₗ[R] M :=
  b.equivFun.symm

/-- Formula companion: the coefficient map `ε` sends `c` to `∑ i, c i • b i`, i.e.
`ε(c_1, …, c_n) = c_1 α_1 + ⋯ + c_n α_n`. -/
theorem basisCoefficientEquiv_apply (b : Module.Basis (Fin n) R M) (c : Fin n → R) :
    basisCoefficientEquiv b c = ∑ i, c i • b i :=
  b.equivFun_symm_apply c

/-- Reverse-direction companion: the inverse of the coefficient map is the canonical coordinate
map `b.equivFun`, so the coefficient tuple of `m` is `b.equivFun m`. -/
theorem basisCoefficientEquiv_symm_apply (b : Module.Basis (Fin n) R M) (m : M) :
    (basisCoefficientEquiv b).symm m = b.equivFun m :=
  DFunLike.congr_fun (LinearEquiv.symm_symm b.equivFun) m

/-- Injectivity companion: distinct coefficient tuples give distinct linear combinations, the
injective half of the coefficient isomorphism. -/
theorem basisCoefficientEquiv_injective (b : Module.Basis (Fin n) R M) :
    Function.Injective (basisCoefficientEquiv b) :=
  (basisCoefficientEquiv b).injective

/-- Theorem 13.4.1: if `{α_i}_{i = 1}^n` is a basis for an `R`-module `M`, then the coefficient
map `ε : R^n → M`, `(c_1, …, c_n) ↦ c_1 α_1 + ⋯ + c_n α_n`, is an `R`-module isomorphism
`basisCoefficientEquiv b : (Fin n → R) ≃ₗ[R] M`; in particular every element `m : M` is
expressed in a unique way as `c_1 α_1 + ⋯ + c_n α_n` with `c_1, …, c_n ∈ R`, i.e. there is
exactly one coefficient tuple `c : Fin n → R` with `∑ i, c i • b i = m`. -/
theorem exists_unique_basis_coefficients (b : Module.Basis (Fin n) R M) (m : M) :
    ∃! c : Fin n → R, ∑ i, c i • b i = m :=
  by
    refine ⟨b.equivFun m, ?_, ?_⟩
    · change (∑ i, b.equivFun m i • b i) = m
      rw [← b.equivFun_symm_apply, b.equivFun.symm_apply_apply]
    · intro c hc
      apply b.equivFun.symm.injective
      rw [b.equivFun.symm_apply_apply, b.equivFun_symm_apply]
      exact hc

end Module.Basis

end
