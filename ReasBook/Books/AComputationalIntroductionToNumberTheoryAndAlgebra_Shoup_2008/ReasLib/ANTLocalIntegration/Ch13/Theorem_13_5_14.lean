/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Isomorphic vector spaces have the same finite dimension (Theorem 13.5.14)

Shoup, **Theorem 13.5.14** (Shoup, Theorem 13.26, §13.5 "Vector spaces and dimension"): if a
vector space `V` over a field `F` has finite dimension `n` and `V` is isomorphic to `V'`, then
`V'` also has finite dimension `n`; equivalently, for finite-dimensional vector spaces,
isomorphism holds exactly when the dimensions agree.

Here the dimension `dim_F (V)` is Mathlib's `Module.finrank F V`, finite dimensionality is the
typeclass `FiniteDimensional F V` (synonym for `Module.Finite F V`), and an isomorphism is a
linear equivalence `V ≃ₗ[F] V'`. The canonical dimension transport is
`LinearEquiv.finrank_eq`; the existence direction of the iff is the Mathlib theorem
`FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq`, whose free-module and strong rank
condition side conditions are discharged automatically in the field setting.
-/

public section

universe u v

open Module

variable {F : Type u} {V V' : Type v}

/-- Theorem 13.5.14 (Shoup, Theorem 13.26): if `V` has finite dimension `n`, so that
`Module.finrank F V = n`, and `e : V ≃ₗ[F] V'` is an isomorphism of vector spaces, then `V'` also
has finite dimension `Module.finrank F V' = n`. -/
theorem LinearEquiv.finrank_of_finiteDimensional [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V'] [FiniteDimensional F V]
    {n : ℕ} (h : Module.finrank F V = n) (e : V ≃ₗ[F] V') :
    FiniteDimensional F V' ∧ Module.finrank F V' = n := ⟨FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective, e.finrank_eq.symm.trans h⟩

/-- Finiteness is transported across a linear equivalence: if `V` is finite dimensional over `F`
and `e : V ≃ₗ[F] V'`, then `V'` is finite dimensional over `F`. -/
theorem FiniteDimensional.of_linearEquiv [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V'] [FiniteDimensional F V] (e : V ≃ₗ[F] V') :
    FiniteDimensional F V' := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective

/-- Two finite-dimensional vector spaces over a field `F` are isomorphic exactly when their
finite dimensions agree. This is the source's statement that two finite-dimensional vector spaces
are isomorphic if and only if they have the same dimension. -/
theorem LinearEquiv.nonempty_iff_finrank_eq [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    [FiniteDimensional F V] [FiniteDimensional F V'] :
    Nonempty (V ≃ₗ[F] V') ↔ Module.finrank F V = Module.finrank F V' := FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq

end
