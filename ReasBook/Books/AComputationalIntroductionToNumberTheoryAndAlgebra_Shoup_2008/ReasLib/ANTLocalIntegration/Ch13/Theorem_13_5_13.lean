/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Theorem 13.5.13: extending a linearly independent family to a basis

Shoup, **Theorem 13.5.13** (printed as Theorem 13.25, Chapter 13, §13.5 "Vector spaces and
dimension"): if `V` is finite dimensional over a field `F`, then every linearly independent family
of elements of `V` can be extended to a basis for `V`.

A family indexed by `ι` is represented by a function `v : ι → V`, finite dimensionality by the
instance `FiniteDimensional F V`, and the extension by a basis `b : Basis (ι ⊕ σ) F V` whose
restriction to the first summand is `v`. The complementary part is supplied by mathlib's
canonical owner `Basis.sumExtend`, indexed by `Basis.sumExtendIndex hv`
(`LinearIndepOn.extend (Set.range v) \ Set.range v`). The source finish "if `{αᵢ}` is a basis of
`V ⧸ W`, then `α₁, …, α_ℓ, β₁, …, β_m` is a basis of `V`" is the same construction applied to
`W = span F (range v)`: a quotient basis gives the extra vectors.
-/

public section

universe u v w

open Module

namespace Ch13

/-- Theorem 13.5.13 (Shoup Theorem 13.25): if `V` is a finite dimensional `F`-vector space and
`v : ι → V` is a linearly independent family, then `v` is extended to a basis of `V`, indexed by
`ι` together with the complementary vectors `Basis.sumExtendIndex hv`, whose restriction to `ι`
is `v`. -/
theorem exists_basis_extending_linearIndependent {F : Type u} {V : Type v} {ι : Type w}
    [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {v : ι → V} (hv : LinearIndependent F v) :
    ∃ b : Basis (ι ⊕ Basis.sumExtendIndex hv) F V, ∀ i : ι, b (Sum.inl i) = v i :=
  ⟨Basis.sumExtend hv, by
      intro i
      simp [Basis.sumExtend, Basis.reindex_apply, Basis.coe_extend]
      rfl⟩

/-- The canonical extension `Basis.sumExtend hv` restricted to the original index `ι` is the
linearly independent family `v`. -/
theorem sumExtend_apply_inl {F : Type u} {V : Type v} {ι : Type w}
    [Field F] [AddCommGroup V] [Module F V] {v : ι → V} (hv : LinearIndependent F v)
    (i : ι) : Basis.sumExtend hv (Sum.inl i) = v i :=
  by
    simp [Basis.sumExtend, Basis.reindex_apply, Basis.coe_extend]
    rfl

end Ch13

end
