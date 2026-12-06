/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_1_2_TrivialGroup

/-!
Definition 6.1.2 — the trivial abelian group

Shoup, §6.1 (after Theorem 6.4): "An abelian group `G` may be trivial, meaning that it consists of
just the zero element `0_G`, with `0_G + 0_G = 0_G`."

The reusable owner of this notion is the `Prop`-valued predicate `Ch6.IsTrivialAddGroup G` on a type
carrying an `AddCommGroup G` instance, whose content is the single-element condition
`Subsingleton G`; it lives in the sibling foundation module
`Ch6.Definition_6_1_2_TrivialGroup`, which downstream §6.1 items import directly. The zero element
`0_G` is already supplied by the ambient `AddCommGroup G` structure, so the source's other readings
are companions rather than a competing bundled owner: the unfolding `Ch6.isTrivialAddGroup_def`, the
order dictionary `Ch6.isTrivialAddGroup_iff_card` (`Nat.card G = 1`, matching the order of a group
in Examples 6.15–6.17), the witness face `Ch6.isTrivialAddGroup_iff_unique`
(`Nonempty (Unique G)`), the set form `Ch6.isTrivialAddGroup_iff_set_subsingleton` (`{0_G}`), the
construction and elimination entries `Ch6.isTrivialAddGroup_of_subsingleton` and
`Ch6.subsingleton_of_isTrivialAddGroup`, the general element clause `Ch6.add_self_eq_self`
(`a + a = a`, which at `a = 0_G` is the displayed `0_G + 0_G = 0_G`), the cyclicity consequence
`Ch6.isAddCyclic_of_isTrivialAddGroup`, and the standard one-point model `PUnit` as
`Ch6.instTrivialAddGroup`.

The labeled main entry below is the theorem `Ch6.trivial_zero_add_zero_eq_zero`, the direct
reading of the source's displayed clause over the reusable owner: for a trivial abelian group `G`
(with `h : Ch6.IsTrivialAddGroup G`) the zero element satisfies `0_G + 0_G = 0_G`. The remaining
source readings are canonical reuse of the foundation API, checked in the labeled `#check` block,
so no redundant owner, alias, or package is introduced.
-/

public section

universe u

open Ch6

namespace Ch6

/-- Definition 6.1.2: an abelian group `G` may be *trivial*, meaning that it consists of just the
zero element `0_G`, with `0_G + 0_G = 0_G`. This is the source-facing statement of the notion,
stated over the chapter predicate `Ch6.IsTrivialAddGroup G` (the single-element condition
`Subsingleton G` on a type carrying `[AddCommGroup G]`); its companions `Ch6.add_self_eq_self`
(`a + a = a` for every `a`, the general form of the displayed clause),
`Ch6.isTrivialAddGroup_iff_card` (the order reading `Nat.card G = 1`), and
`Ch6.isTrivialAddGroup_iff_unique` (the single-element
witness reading `Nonempty (Unique G)`) are checked below. -/
theorem trivial_zero_add_zero_eq_zero {G : Type u} [AddCommGroup G] (h : IsTrivialAddGroup G) :
    (0 : G) + 0 = 0 :=
  sorry

end Ch6

-- Definition 6.1.2 (main labeled entry, verified below): for a trivial abelian group `G`, the zero
-- element satisfies `0_G + 0_G = 0_G`; the reusable owner is the predicate
-- `Ch6.IsTrivialAddGroup G` over `[AddCommGroup G]`, with the single-element, order, witness, set,
-- and displayed-addition readings in `Ch6.Definition_6_1_2_TrivialGroup`.
#check @Ch6.IsTrivialAddGroup
#check @Ch6.trivial_zero_add_zero_eq_zero
#check @Ch6.isTrivialAddGroup_def
#check @Ch6.isTrivialAddGroup_iff_card
#check @Ch6.isTrivialAddGroup_iff_unique
#check @Ch6.isTrivialAddGroup_iff_set_subsingleton

-- Definition 6.1.2, construction, elimination, displayed-addition, cyclicity, and standard-model
-- entries (source prose: the zero element satisfies `0_G + 0_G = 0_G`, and the one-point group is
-- the canonical trivial group).
#check @Ch6.isTrivialAddGroup_of_subsingleton
#check @Ch6.subsingleton_of_isTrivialAddGroup
#check @Ch6.add_self_eq_self
#check @Ch6.isAddCyclic_of_isTrivialAddGroup
#check @Ch6.instTrivialAddGroup

end
