/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Remark 13.5.2: transition to the dimension of subspaces

Shoup, **Remark 13.5.2** (section 13.5, "Vector spaces and dimension"): *"We next examine the
dimension of subspaces of finite dimensional vector spaces."*

This remark announces the topic of section 13.5 and asserts no independent proposition of its own.
For a subspace `W` of a finite dimensional vector space `V` the announced mathematics is that `W` is
itself finite dimensional with `dim W ≤ dim V`, and that `dim W = dim V` holds exactly when `W = V`.
Shoup proves this two-clause statement as Theorem 13.23 (formalized in that item's file); the
individual clauses are already owned by the canonical mathlib `Submodule.finrank` API.

The canonical owners of the announced mathematics are recorded in the labeled `#check` block below;
later files (`Theorem 13.23`, `Theorem 13.24`) consume those declarations directly.
-/

open Module

/- Remark 13.5.2: dimension of subspaces of finite dimensional vector spaces.

For a subspace `W` of a finite dimensional `K`-vector space `V`, the announced mathematics is
that `W` is itself finite dimensional, that `finrank K W ≤ finrank K V`, and that
`W = ⊤` holds exactly when `finrank K W = finrank K V`. -/
#check (FiniteDimensional.finiteDimensional_submodule :
  ∀ {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : Submodule K V), FiniteDimensional K S)
#check (Submodule.finrank_le :
  ∀ {R : Type*} {M : Type*} [Ring R] [StrongRankCondition R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (s : Submodule R M), finrank R s ≤ finrank R M)
#check (Submodule.eq_top_iff_finrank_eq :
  ∀ {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {W : Submodule K V}, W = ⊤ ↔ finrank K W = finrank K V)
