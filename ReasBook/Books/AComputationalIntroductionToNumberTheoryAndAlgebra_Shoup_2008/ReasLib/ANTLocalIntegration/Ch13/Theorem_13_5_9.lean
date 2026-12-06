/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Theorem 13.5.9: finite dimension and dimension are invariant under isomorphism

Shoup, **Theorem 13.5.9** (Theorem 13.26, section 13.5, "Vector spaces and dimension"): if `V`
is a vector space over `F` of finite dimension `n` and `V` is isomorphic to `V'`, then `V'` is
also of finite dimension `n`.

The source field `F` is represented by `K`, the source isomorphism by a bundled linear equivalence
`e : V ≃ₗ[K] V'`, and the source dimension `dim_F` by `Module.finrank K`. The canonical owners are
`LinearEquiv.finiteDimensional` (transport of finiteness along the equivalence) and
`LinearEquiv.finrank_eq` (invariance of `Module.finrank`). The numeral `n` is not a parameter: it
is recovered from `Module.finrank K V`.
-/

public section

universe u v

variable {K : Type u} {V : Type v} {V' : Type v}
variable [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- Theorem 13.5.9: if `V` is finite dimensional over `K` and `e : V ≃ₗ[K] V'` is a linear
equivalence, then `V'` is finite dimensional over `K` and has the same dimension as `V`, that is
`Module.finrank K V' = Module.finrank K V`. -/
theorem theyAreAlsoFiniteDimensionalAndDimension [FiniteDimensional K V] (e : V ≃ₗ[K] V') :
    FiniteDimensional K V' ∧ Module.finrank K V' = Module.finrank K V := ⟨e.finiteDimensional, e.finrank_eq.symm⟩

/-- Theorem 13.5.9, cardinal-rank form: a linear equivalence `e : V ≃ₗ[K] V'` preserves
`Module.rank K`, the bridge to the finite-dimensional dimension statement. -/
theorem theyAreAlsoFiniteDimensionalAndDimension_rank (e : V ≃ₗ[K] V') :
    Module.rank K V' = Module.rank K V := e.rank_eq.symm
