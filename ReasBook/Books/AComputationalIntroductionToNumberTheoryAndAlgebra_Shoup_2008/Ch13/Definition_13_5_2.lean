/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Definition 13.5.2: the dimension of a finitely generated vector space

Shoup, **Definition 13.5.2** (Definition 13.21, section 13.5, "Vector spaces and dimension"): if
`V` is a finitely generated vector space over a field `F`, the common size of any basis is called
the dimension of `V`, written `dim_F (V)`.

Mathlib owns this notion as `Module.finrank K V` for a `K`-vector space `V`
(`[Field K] [AddCommGroup V] [Module K V]`). The common-size property of bases is available as
`Module.finrank_eq_card_basis` (a `K`-basis indexed by a finite type has size `Module.finrank K V`),
together with its `Finset` and `Nat.card` variants. No new declaration is introduced; the labeled
`#check` block below records the canonical owners that later files consume.
-/

universe u v

open Module

-- Definition 13.5.2: for a vector space `V` over a field `K`, the dimension `dim_F (V)` is
-- `Module.finrank K V`, the common size of any `K`-basis, as stated by
-- `Module.finrank_eq_card_basis`.
#check Module.finrank
#check @Module.finrank_eq_card_basis
#check @Module.finrank_eq_card_finset_basis
#check @Module.finrank_eq_nat_card_basis
