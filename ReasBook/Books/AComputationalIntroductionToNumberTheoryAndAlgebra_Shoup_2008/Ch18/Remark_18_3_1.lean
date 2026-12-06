/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Coordinate vectors relative to a fixed basis (Shoup, Remark 18.3.1)

Fix a basis `𝒮 = (γ₁, …, γ_ℓ)` of the `F`-vector space `V`, modeled as
`S : Module.Basis (Fin ℓ) F V`.  The coordinate vector `Vec_𝒮 (δ) ∈ F^{1×ℓ}` is mathlib's
`S.equivFun δ : Fin ℓ → F` (row convention: functions `Fin ℓ → F`), and the map
`Vec_𝒮 : V → F^{1×ℓ}` is the linear equivalence `S.equivFun` (alias of `S.repr`
composed with `Finsupp.equivFunOnFinite`).  The entries are recovered by
`Module.Basis.equivFun_apply` and the reconstruction identity is
`Module.Basis.sum_equivFun`; the labeled check-only bridge below records these statements in
the `Fin ℓ → F` convention of §18.3.
-/

/- Remark 18.3.1 (1): with the coordinate vector `Vec_𝒮(δ) = b.equivFun δ : ι → R`
(the source's `F^{1×ℓ}`), the reconstruction identity `δ = ∑ i, (Vec_𝒮(δ)) i • γ_i` holds. -/
#check ((Module.Basis.sum_equivFun : ∀ {ι : Type*} [Fintype ι] {R : Type*} {M : Type*}
  [Semiring R] [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) (u : M),
    ∑ i, b.equivFun u i • b i = u))

/- Remark 18.3.1 (2): a coefficient family `c : ι → R` satisfies
`δ = ∑ i, c i • γ_i` exactly when `c` is the coordinate vector `b.equivFun δ`;
this is existence and uniqueness of the coordinate vector. -/
#check ((Module.Basis.repr_sum_self : ∀ {ι : Type*} [Fintype ι] {R : Type*} {M : Type*}
  [Semiring R] [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M) (c : ι → R),
    b.repr (∑ i, c i • b i) = c))

/- Remark 18.3.1 (3): the coordinate map `Vec_𝒮 : V → (Fin ℓ → F)`, the source's
`F^{1×ℓ}`, is a vector space isomorphism, here the linear equivalence `b.equivFun`. -/
#check ((Module.Basis.equivFun : ∀ {ι : Type*} [Fintype ι] {R : Type*} {M : Type*}
  [Semiring R] [AddCommMonoid M] [Module R M],
    Module.Basis ι R M → M ≃ₗ[R] (ι → R)))
