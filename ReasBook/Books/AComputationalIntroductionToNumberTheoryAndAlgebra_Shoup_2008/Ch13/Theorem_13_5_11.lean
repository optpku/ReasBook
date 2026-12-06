/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Theorem 13.5.11: rank–nullity for an `F`-linear map

Shoup, **Theorem 13.5.11** (Theorem 13.28, section 13.5, "Vector spaces and dimension"): if `V`
is a finite-dimensional vector space over a field `F` and `ρ : V → V'` is an `F`-linear map, then
`Im ρ` is a finite-dimensional vector space and
`dim_F (V) = dim_F (Im ρ) + dim_F (Ker ρ)`.

The image `Im ρ` is the canonical submodule `LinearMap.range f`, the kernel `Ker ρ` is
`LinearMap.ker f`, and `dim_F` is `Module.finrank F` (Definition 13.5.2). Mathlib already owns
the finiteness of the image as the instance `LinearMap.finiteDimensional_range` and the
dimension identity as `LinearMap.finrank_range_add_finrank_ker`; the checks below record the
source's two clauses without introducing a new owner.
-/

section

variable {F : Type} {V : Type} {V' : Type} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [AddCommGroup V'] [Module F V'] (f : V →ₗ[F] V')

/- Theorem 13.5.11: if `V` is a finite-dimensional vector space over a field `F` and
`f : V →ₗ[F] V'` is an `F`-linear map, then `Im f = f.range` is a finite-dimensional vector
space, and `dim_F V = dim_F (Im f) + dim_F (Ker f)`. -/
#check (⟨LinearMap.finiteDimensional_range (K := F) f,
  (LinearMap.finrank_range_add_finrank_ker f).symm⟩ :
  FiniteDimensional F (LinearMap.range f) ∧
    Module.finrank F V =
      Module.finrank F (LinearMap.range f) + Module.finrank F (LinearMap.ker f))

end
