/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

public section

/-!
# Theorem 13.5.6: any two bases of a finitely generated vector space have the same size

Shoup, **Theorem 13.5.6** (source Theorem 13.20, section 13.5, "Vector spaces and dimension"):
if `V` is a finitely generated vector space over a field `K`, then any two bases for `V` have
the same size.

Mathlib owns the common size of a basis as `Module.finrank K V`; the size of a basis indexed by
`ι` is `Nat.card ι` (`Module.finrank_eq_nat_card_basis`). The two theorems below record the
source statement and its dimension normal form.
-/

universe u v w w'

namespace Module

/-- Theorem 13.5.6 (source Theorem 13.20): if `V` is a finitely generated `K`-vector space,
then any two `K`-bases of `V` have the same size, i.e. their index types have equal `Nat.card`. -/
theorem basis_card_eq_of_finiteDimensional {K : Type u} {V : Type v} {ι : Type w} {ι' : Type w'}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (b : Basis ι K V) (b' : Basis ι' K V) : Nat.card ι = Nat.card ι' := (Module.finrank_eq_nat_card_basis b).symm.trans (Module.finrank_eq_nat_card_basis b')

/-- Every basis of a finitely generated `K`-vector space has size the dimension of the space:
the index type of a `K`-basis of `V` has cardinality `Module.finrank K V`. -/
theorem finrank_eq_nat_card_finiteDimensional_basis {K : Type u} {V : Type v} {ι : Type w}
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (b : Basis ι K V) : Module.finrank K V = Nat.card ι := Module.finrank_eq_nat_card_basis b

end Module
