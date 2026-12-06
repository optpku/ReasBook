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
# Example 13.5.1: cardinalities of finite vector spaces and their quotients

Shoup, **Example 13.5.1** (printed as Example 13.31, Chapter 13, §13.5 "Vector spaces and
dimension"): for a finite field `F` with `|F| = q` and a finite dimensional `F`-vector space `V`
with `dim_F V = n`, one has `|V| = q ^ n`. For a subspace `W` with `dim_F W = m`, one has
`|W| = q ^ m`, `dim_F (V ⧸ W) = n - m`, and hence `|V ⧸ W| = q ^ (n - m)`. Viewing `V` and `W` as
additive groups, the index of `W` in `V` is `[V : W] = |V ⧸ W| = |V| / |W| = q ^ (n - m)`.

Mathlib owns every ingredient: `Module.natCard_eq_pow_finrank` for `|V| = q ^ n`,
`Submodule.finrank_quotient` for `dim_F (V ⧸ W) = n - m`,
`Submodule.card_eq_card_quotient_mul_card` for the exact factorisation
`|V| = |W| * |V ⧸ W|` (the point-free form of `|V ⧸ W| = |V| / |W|` in `ℕ`), and
`AddSubgroup.index_eq_card` for `[V : W] = |V ⧸ W|`. The labelled entry below packages the
quotient cardinality; the two companion theorems record the ratio and index clauses.
-/

universe u

namespace Ch13

@[expose] public section

/-- Example 13.5.1: if `K` is a finite field with `|K| = q`, `V` is a finite dimensional
`K`-vector space with `dim_K V = n`, and `W` is a subspace with `dim_K W = m`, then the quotient
space `V ⧸ W` has cardinality `|V ⧸ W| = q ^ (n - m)`.

This is `|V ⧸ W| = |K| ^ dim_K (V ⧸ W)` (`Module.natCard_eq_pow_finrank`) combined with
`dim_K (V ⧸ W) = n - m` (`Submodule.finrank_quotient`). -/
theorem example_13_5_1_card_quotient_eq (K : Type u) [Field K] [Fintype K] (V : Type u)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W : Submodule K V) (q n m : ℕ)
    (hq : Fintype.card K = q) (hn : Module.finrank K V = n) (hm : Module.finrank K W = m) :
    Nat.card (V ⧸ W) = q ^ (n - m) :=
  sorry

/-- Example 13.5.1: viewing `V` and `W` as additive groups, the index of `W` in `V` is the
cardinality of the quotient `V ⧸ W`, i.e. `[V : W] = |V ⧸ W|`. -/
theorem example_13_5_1_addSubgroup_index_eq_card_quotient (K : Type u) [Field K] (V : Type u)
    [AddCommGroup V] [Module K V] (W : Submodule K V) :
    W.toAddSubgroup.index = Nat.card (V ⧸ W) :=
  sorry

/-- Example 13.5.1: the exact factorisation `|V| = |W| * |V ⧸ W|` underlying
`|V ⧸ W| = |V| / |W|`, stated without `ℕ`-division side conditions. -/
theorem example_13_5_1_card_eq_mul_card_quotient (K : Type u) [Field K] (V : Type u)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W : Submodule K V) :
    Nat.card V = Nat.card (W : Type u) * Nat.card (V ⧸ W) :=
  sorry

end

end Ch13

-- Canonical mathlib owners underlying Example 13.5.1.
#check @Module.natCard_eq_pow_finrank
#check @Submodule.finrank_quotient
#check @Submodule.card_eq_card_quotient_mul_card
#check @AddSubgroup.index_eq_card
#check @Ch13.example_13_5_1_card_quotient_eq
#check @Ch13.example_13_5_1_addSubgroup_index_eq_card_quotient
#check @Ch13.example_13_5_1_card_eq_mul_card_quotient
