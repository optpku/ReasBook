/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The coordinate vector of an element of a module with a basis (Definition 14.4.2)

Shoup, §14.2 "Matrices and linear maps": let `M` be an `R`-module with basis
`S = (α₁, …, αₘ)`. Every `α ∈ M` has a unique expression `α = c₁ α₁ + ⋯ + cₘ αₘ`, and the
*coordinate vector* `Vec_S (α) := (c₁, …, cₘ) ∈ R^{1×m}` of `α` relative to `S` is that tuple of
coefficients.

The canonical mathlib owner of `Vec_S` is `Basis.equivFun : M ≃ₗ[R] (ι → R)` for a finite index
type `ι`; row vectors `R^{1×m}` are represented by the function space `ι → R`. The source-facing
entry below is a thin bridge onto that owner, and the coefficient rule, the inverse rule
(Shoup Theorem 13.14's `ε`, sending a coefficient tuple to its linear combination), the value on
basis vectors and the uniqueness of coordinates are recorded as companions.
-/

public section

open Module

universe u v

namespace Module.Basis

variable {ι : Type u} {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Definition 14.4.2. The coordinate vector `Vec_S α` of `α : M` relative to a basis `S = b` of
`M`: the row vector `R^{1×m}` of coefficients `c₁, …, cₘ` in the unique expression
`α = c₁ α₁ + ⋯ + cₘ αₘ`. Realized as the canonical linear equivalence `b.equivFun`
`M ≃ₗ[R] (ι → R)`, whose inverse is the map of Theorem 13.14. -/
noncomputable abbrev coordVec [Finite ι] (b : Basis ι R M) : M ≃ₗ[R] ι → R :=
  b.equivFun

/-- Companion normal form for Definition 14.4.2: the coordinate vector map `Vec_S` is the
canonical mathlib linear equivalence `Basis.equivFun`. -/
theorem coordVec_def [Finite ι] (b : Basis ι R M) : coordVec b = b.equivFun :=
  sorry

/-- Companion coefficient rule for Definition 14.4.2: the coordinate vector `Vec_S α` is the
coefficient function of `α` relative to `S`, i.e. `Vec_S α = b.repr α`. -/
theorem coordVec_apply [Finite ι] (b : Basis ι R M) (α : M) :
    (coordVec b α : ι → R) = b.repr α :=
  sorry

/-- Companion inverse rule for Definition 14.4.2: the inverse coordinate map sends the coefficient
tuple `c` to the linear combination `∑ i, c i • b i` (the map `ε` of Shoup Theorem 13.14). -/
theorem coordVec_symm_apply [Fintype ι] (b : Basis ι R M) (c : ι → R) :
    (coordVec b).symm c = ∑ i, c i • b i :=
  sorry

/-- Companion value on basis vectors for Definition 14.4.2: the coordinate vector of the basis
vector `b i` is the unit coordinate vector concentrated at `i`. -/
theorem coordVec_basis [Finite ι] [DecidableEq ι] (b : Basis ι R M) (i : ι) :
    coordVec b (b i) = Pi.single i 1 :=
  sorry

/-- Companion uniqueness rule for Definition 14.4.2: the coefficient tuple of the linear
combination `∑ i, c i • b i` is `c` itself, so the coordinates of an element are unique. -/
theorem coordVec_sum [Fintype ι] (b : Basis ι R M) (c : ι → R) :
    b.repr (∑ i, c i • b i) = c :=
  sorry

end Module.Basis

end

-- Canonical reuse: the source's coefficient rule is mathlib's `Basis.equivFun_apply`, and the
-- unit coordinate vectors of the basis elements are `Basis.equivFun_self`.
#check @Module.Basis.equivFun_apply
#check @Module.Basis.equivFun_self
