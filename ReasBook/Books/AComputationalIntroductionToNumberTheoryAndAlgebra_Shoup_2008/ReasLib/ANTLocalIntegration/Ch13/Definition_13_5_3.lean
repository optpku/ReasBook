/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Definition 13.5.3: observations on dimension, finite dimensionality, and bases

Shoup, **Definition 13.5.3** (Remark after Definition 13.21, §13.5 "Vector spaces and
dimension") records three consequences of the definition of the dimension `dim_F (V)` of a
finitely generated vector space `V` over a field `F`:

1. `dim_F (V) = 0` if and only if `V` is the trivial vector space, i.e. `V = {0_V}`;
2. a finitely generated vector space is also called a finite dimensional vector space, and the
   textbook adopts this terminology;
3. if `V` is finite dimensional, it has a basis, and any two bases have the same size, that size
   being the dimension of `V`.

Mathlib owns the dimension as `Module.finrank K V` and the finite dimensionality of a module as
the class `Module.Finite K V`, whose canonical basis producer is `Module.finBasis K V`; the
common-size property of bases is `Module.finrank_eq_card_basis` (recorded in Definition 13.5.2).
The clauses below re-expose these canonical owners as atomic source-facing statements; clause
(1) is a thin bridge whose right-hand side is the subsingleton form `Subsingleton V` of
`V = {0_V}`.
-/

public section

universe u v uι uκ

namespace Module

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/-- Definition 13.5.3 (1). A finitely generated `K`-vector space `V` has dimension zero,
i.e. `Module.finrank K V = 0`, if and only if it is the trivial vector space `{0_V}`, expressed
as `Subsingleton V`. -/
theorem finrank_eq_zero_iff_subsingleton [Module.Finite K V] :
    finrank K V = 0 ↔ Subsingleton V :=
  sorry

/-- Definition 13.5.3 (1). A finitely generated `K`-vector space `V` has dimension zero,
i.e. `Module.finrank K V = 0`, if and only if every element of `V` is `0`, i.e.
`∀ x : V, x = 0`. -/
theorem finrank_eq_zero_iff_forall_eq_zero [Module.Finite K V] :
    finrank K V = 0 ↔ ∀ x : V, x = 0 :=
  sorry

/- Definition 13.5.3 (2). A finitely generated module over the field `K`, i.e. a `K`-vector
space with `Module.Finite K V`, is called a finite dimensional `K`-vector space; this is the
mathlib class `FiniteDimensional K V` (definitionally `Module.Finite K V`), not a new owner. -/
#check @FiniteDimensional
#check @Module.finBasis

/-- Definition 13.5.3 (3), existence of a basis. Every finite dimensional (finitely
generated) `K`-vector space has a `K`-basis. -/
theorem exists_basis [Module.Finite K V] :
    Nonempty (Basis (Fin (finrank K V)) K V) :=
  sorry

/-- Definition 13.5.3 (3), common size of bases. Any two `K`-bases of a finite dimensional
`K`-vector space have the same size. -/
theorem card_basis_eq_card_basis [Module.Finite K V] {ι : Type uι} {κ : Type uκ} [Fintype ι]
    [Fintype κ] (b : Basis ι K V) (c : Basis κ K V) :
    Fintype.card ι = Fintype.card κ :=
  sorry

/-- Definition 13.5.3 (3), dimension as common basis size. Any `K`-basis of a finite
dimensional `K`-vector space has size the dimension `Module.finrank K V`. -/
theorem card_basis_eq_finrank [Module.Finite K V] {ι : Type uι} [Fintype ι]
    (b : Basis ι K V) : Fintype.card ι = finrank K V :=
  sorry

end Module
