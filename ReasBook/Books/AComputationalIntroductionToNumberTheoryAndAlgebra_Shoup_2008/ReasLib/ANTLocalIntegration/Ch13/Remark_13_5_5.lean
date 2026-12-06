/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Remark 13.5.5: subspaces of finite dimensional vector spaces

Shoup, **Remark 13.5.5** (Theorem 13.23 in the book's numbering, Chapter 13, §13.5 "Vector
spaces and dimension"): if `V` is a finite dimensional `F`-vector space and `W` is a subspace of
`V`, then `W` is finite dimensional with `dim_F W ≤ dim_F V`, and moreover
`dim_F W = dim_F V` if and only if `W = V`.

The submodule identity `W = ⊤` is the canonical Lean spelling of `W = V`, and `Module.finrank F`
is `dim_F`. Both clauses are mathlib facts: `Submodule.finrank_le` and
`Submodule.eq_top_of_finrank_eq`, with the converse direction of the equivalence supplied by
the standard top-subspace API (`Submodule.finrank_top`).
-/

@[expose] public section

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Remark 13.5.5: a subspace `W` of a finite dimensional `F`-vector space `V` is finite
dimensional with `dim_F W ≤ dim_F V`. -/
theorem remark_13_5_5_finrank_le (W : Submodule F V) :
    FiniteDimensional F W ∧ Module.finrank F W ≤ Module.finrank F V :=
  sorry

/-- Remark 13.5.5: for a subspace `W` of a finite dimensional `F`-vector space `V`, the
dimensions agree, `dim_F W = dim_F V`, if and only if `W` is the whole space, `W = ⊤`. -/
theorem remark_13_5_5_finrank_eq_iff (W : Submodule F V) :
    Module.finrank F W = Module.finrank F V ↔ W = ⊤ :=
  sorry

/-- Remark 13.5.5, combined form: a subspace of a finite dimensional `F`-vector space is
finite dimensional, its dimension is bounded by the ambient dimension, and the two dimensions
are equal exactly when the subspace is the whole space. -/
theorem remark_13_5_5_finrank_le_and_eq_top_iff (W : Submodule F V) :
    FiniteDimensional F W ∧ Module.finrank F W ≤ Module.finrank F V ∧
      (Module.finrank F W = Module.finrank F V ↔ W = ⊤) :=
  sorry

-- Canonical mathlib owners underlying Remark 13.5.5.
#check @Submodule.finrank_le
#check @Submodule.eq_top_of_finrank_eq
