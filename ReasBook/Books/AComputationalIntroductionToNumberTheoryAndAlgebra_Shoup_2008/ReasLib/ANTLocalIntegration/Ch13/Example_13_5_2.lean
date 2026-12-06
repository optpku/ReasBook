/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Quotient.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Example 13.5.2: cardinalities of finite vector spaces, subspaces and quotients

Shoup, **Example 13.5.2** (printed as Example 13.31): for a finite field `F` with `|F| = q`, a
finite dimensional `F`-vector space `V` with `dim_F V = n` satisfies `|V| = q ^ n`. For a
subspace `W` with `dim_F W = m`, one has `|W| = q ^ m`, `dim_F (V ⧸ W) = n - m`, hence
`|V ⧸ W| = q ^ (n - m)`; viewing both as additive groups gives index `[V : W] = |V ⧸ W|`, the
exact factorisation `|V| = |W| * |V ⧸ W|` (division-free form of `|V| / |W|`), and
`[V : W] = q ^ (n - m)`. All facts are thin bridges over existing mathlib owners.

Every ingredient is mathlib API: `Module.natCard_eq_pow_finrank`,
`Submodule.finrank_quotient`, `Submodule.card_eq_card_quotient_mul_card` and
`AddSubgroup.index_eq_card`. The closing prose of the source on dimension and linear maps
belongs to the following item and is not stated here.
-/

universe u

namespace Ch13

@[expose] public section

/-- Example 13.5.2 (1): if `K` is a field with `Nat.card K = q` and `V` is a finite dimensional
`K`-vector space with `dim_K V = n`, then `|V| = q ^ n`. -/
theorem example_13_5_2_card_eq_pow_finrank (K : Type u) [Field K] [Finite K] (V : Type u)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (q n : ℕ)
    (hq : Nat.card K = q) (hn : Module.finrank K V = n) :
    Nat.card V = q ^ n :=
  sorry

/-- Example 13.5.2 (2): if `K` is a field with `Nat.card K = q` and `W` is a subspace of a
finite dimensional `K`-vector space `V` with `dim_K W = m`, then `|W| = q ^ m`. -/
theorem example_13_5_2_card_subspace_eq_pow_finrank (K : Type u) [Field K] [Finite K] (V : Type u)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W : Submodule K V) (q m : ℕ)
    (hq : Nat.card K = q) (hm : Module.finrank K W = m) :
    Nat.card W = q ^ m :=
  sorry

/-- Example 13.5.2 (3): over a field `K`, a subspace `W` of a finite dimensional `K`-vector
space `V` with `dim_K V = n` and `dim_K W = m` satisfies `dim_K (V ⧸ W) = n - m`. -/
theorem example_13_5_2_finrank_quotient (K : Type u) [Field K] (V : Type u)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W : Submodule K V) (n m : ℕ)
    (hn : Module.finrank K V = n) (hm : Module.finrank K W = m) :
    Module.finrank K (V ⧸ W) = n - m :=
  sorry

/-- Example 13.5.2 (4): if `K` is a field with `Nat.card K = q`, `V` is a finite dimensional
`K`-vector space with `dim_K V = n` and `W` is a subspace with `dim_K W = m`, then the quotient
space has cardinality `|V ⧸ W| = q ^ (n - m)`. -/
theorem example_13_5_2_card_quotient_eq (K : Type u) [Field K] [Finite K] (V : Type u)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W : Submodule K V) (q n m : ℕ)
    (hq : Nat.card K = q) (hn : Module.finrank K V = n) (hm : Module.finrank K W = m) :
    Nat.card (V ⧸ W) = q ^ (n - m) :=
  sorry

/-- Example 13.5.2 (5): viewing `V` and `W` as additive groups, the index of `W` in `V` is the
cardinality of the quotient `V ⧸ W`, that is `[V : W] = |V ⧸ W|`. -/
theorem example_13_5_2_index_eq_card_quotient (K : Type u) [Field K] (V : Type u)
    [AddCommGroup V] [Module K V] (W : Submodule K V) :
    W.toAddSubgroup.index = Nat.card (V ⧸ W) :=
  sorry

/-- Example 13.5.2 (6): the exact factorisation `|V| = |W| · |V ⧸ W|` underlying
`|V| / |W| = |V ⧸ W|`, stated without `ℕ`-division side conditions. -/
theorem example_13_5_2_card_eq_mul_card_quotient (K : Type u) [Field K] (V : Type u)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W : Submodule K V) :
    Nat.card V = Nat.card W * Nat.card (V ⧸ W) :=
  sorry

/-- Example 13.5.2 (7): in the full setup of the example, the index of `W` in `V` is
`[V : W] = q ^ (n - m)`. -/
theorem example_13_5_2_index_eq_pow (K : Type u) [Field K] [Finite K] (V : Type u) [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (W : Submodule K V) (q n m : ℕ)
    (hq : Nat.card K = q) (hn : Module.finrank K V = n) (hm : Module.finrank K W = m) :
    W.toAddSubgroup.index = q ^ (n - m) :=
  sorry

end

end Ch13

-- Canonical mathlib owners underlying Example 13.5.2.
#check @Module.natCard_eq_pow_finrank
#check @Submodule.finrank_quotient
#check @Submodule.card_eq_card_quotient_mul_card
#check @AddSubgroup.index_eq_card
