/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Proposition 13.5.1: bases of finitely generated vector spaces

Shoup, **Proposition 13.5.1** (section 13.5, "Vector spaces and dimension"): a vector space `V`
over a field `F` is finitely generated if `V = span_F {α₁, …, αₙ}` for some `α₁, …, αₙ ∈ V`, and
the main results for such spaces are that (1) every finitely generated vector space has a basis,
and (2) all such bases have the same number of elements.

Mathlib owns finite generation as `FiniteDimensional K V` (equivalently `Module.Finite K V`, the
condition `Submodule.span K (Set.range α) = ⊤`), a basis as the bundled type `Module.Basis ι K V`,
and the common size of bases as `Module.finrank K V` via `Module.finrank_eq_card_basis`. Clause
(1) is stated below; clause (2) is the canonical finrank API, recorded by the labeled `#check`
block at the end.
-/

open Module

universe u v w

public section

/-- Proposition 13.5.1 (1): every finitely generated vector space `V` over a field `K` has a basis
indexed by a finite type. Finite generation is meant in the source sense `V = span_K {α₁, …, αₙ}`
for some `α₁, …, αₙ ∈ V`; in mathlib this is the equivalent condition
`FiniteDimensional K V` (equivalently `Module.Finite K V`). -/
theorem proposition_13_5_1_exists_basis {K : Type u} {V : Type v} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] : ∃ (ι : Type v) (b : Module.Basis ι K V), Finite ι :=
  sorry

end

-- Proposition 13.5.1 (2): all bases of a finitely generated vector space have the same number of
-- elements, namely `Module.finrank K V`; this is the canonical `Module.finrank_eq_card_basis`
-- (with its `Finset`-indexed variant for source-style finite lists of spanning vectors).
section

variable {K : Type u} {V : Type w} [Field K] [AddCommGroup V] [Module K V]

#check @Module.finrank_eq_card_basis K V _ _ _ _
#check @Module.finrank_eq_card_finset_basis K V _ _ _ _

end
