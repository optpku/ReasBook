/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Definition_13_5_3

/-!
# Definition 13.5.4: the dimension of a finitely generated vector space

Shoup, **Definition 13.5.4** (labelled Definition 13.21 in the source text, section 13.5 "Vector
spaces and dimension"): if `V` is a finitely generated vector space over a field `F`, the common
size of any basis is called the dimension of `V`, written `dim_F (V)`. Moreover
`dim_F (V) = 0` if and only if `V` is the trivial vector space `{0_V}`, a finitely generated
vector space is also called a *finite dimensional* vector space, and — summing up the section —
a finite dimensional `V` has a basis, any two bases have the same size, and that common size is
the dimension.

Mathlib owns the dimension as `Module.finrank K V`, with the common-size property of bases given
by `Module.finrank_eq_card_basis` and its `Finset`/`Nat.card` variants, and the exact
zero-dimension characterization `finrank_zero_iff_forall_zero`, which requires
`[FiniteDimensional K V]`. The terminology "finite dimensional" is the class
`FiniteDimensional K V`, definitionally the finitely generated condition `Module.Finite K V`, and
under it `Module.finBasis` supplies a basis indexed by `Fin (finrank K V)`. The project bridge
`Module.finrank_eq_zero_iff_forall_eq_zero` from Definition 13.5.3 states the same zero-dimension
clause under the spelling `[Module.Finite K V]`; it is not a replacement for the mathlib theorem,
only the project-level owner at the definitionally-equal hypothesis. This item introduces no new
mathematical object, so no declaration is added; the labeled `#check` block below records the
canonical owners consumed downstream.
-/

universe u v

open Module FiniteDimensional

section Dimension

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

/- Definition 13.5.4: the dimension `dim_F (V)` of a finitely generated vector space is the
noncomputable natural-number invariant `Module.finrank K V`. -/
#check Module.finrank
#check @Module.finrank_eq_nat_card_basis
#check @Module.finrank_eq_card_basis
#check @Module.finrank_eq_card_finset_basis

/- Basis existence for a finite dimensional (finitely generated) `V`. -/
#check @Module.finBasis

/- Zero-dimension characterization `finrank K V = 0 ↔ V = {0_V}`, requiring
`[FiniteDimensional K V]`. -/
#check @finrank_zero_iff_forall_zero

/- Project bridge from Definition 13.5.3, stated under `[Module.Finite K V]`. -/
#check @Module.finrank_eq_zero_iff_forall_eq_zero

end Dimension
