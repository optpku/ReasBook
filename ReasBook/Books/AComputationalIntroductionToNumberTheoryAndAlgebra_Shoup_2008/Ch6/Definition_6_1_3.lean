/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finite.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Card

/-!
# Definition 6.1.3: the order of an abelian group

Shoup, Definition 6.1.3: an abelian group `G` may be infinite or finite. When `G` is finite its
*order* is the number of elements in the underlying set `G`; otherwise `G` is said to have
*infinite order*.

The underlying set of `G` is the carrier type `G` itself, so the source's "number of elements in
`G`" is mathlib's `Fintype.card G`, whose junk-free extension to possibly infinite types is
`Nat.card G`. The two clauses of the definition become the `Prop`-valued predicate
`Ch6.IsFiniteOrder G` (definitionally `Finite G`) and its negation `¬ IsFiniteOrder G`, which is
exactly `Infinite G` (`Ch6.not_isFiniteOrder_iff_infinite`). The order itself is *not* redefined:
the dictionary with `Fintype.card`/`Nat.card` is exposed by `Ch6.order_eq_card_of_finite` and
`Ch6.not_isFiniteOrder_iff_card_eq_zero`.

These companions are the vocabulary used downstream in Examples 6.15–6.17 (`|Z_n| = n`,
`|Z_n^*| = φ(n)`, `|Z|` infinite) and in the later cyclic-group theorems, which import this module
directly instead of the full item file.
-/

public section

universe u

namespace Ch6

/-- Definition 6.1.3 (1): an abelian group `G` has *finite order* when its underlying set `G` is
finite. In that case the order of `G` is the number of elements of `G`, `Fintype.card G`. The
predicate is definitionally mathlib's `Finite G`; the companion lemma `Ch6.isFiniteOrder_def`
records that unfolding, and `Ch6.order_eq_card_of_finite` records the order dictionary. -/
@[stacks 0613, expose] def IsFiniteOrder (G : Type u) [AddCommGroup G] : Prop :=
  Finite G

/-- Definition 6.1.3 (1): the finite-order half of the group-order dichotomy, stated as a
recognizer. An abelian group whose carrier is finite has finite order; this is the reading of the
source's first clause used when a `Finite` witness is available. -/
@[stacks 0613]
theorem isFiniteOrder_of_finite (G : Type u) [AddCommGroup G] [Finite G] :
    IsFiniteOrder G :=
  sorry

/-- Definition 6.1.3 (2): the "otherwise" clause of the group-order dichotomy. An abelian group has
*infinite order* exactly when it does not have finite order, i.e. when its underlying set `G` is
infinite: `¬ Ch6.IsFiniteOrder G ↔ Infinite G`. -/
@[stacks 0613]
theorem not_isFiniteOrder_iff_infinite (G : Type u) [AddCommGroup G] :
    ¬ IsFiniteOrder G ↔ Infinite G :=
  sorry

/-- The defining unfolding of `Ch6.IsFiniteOrder`: an abelian group has finite order exactly when
its underlying set is finite. -/
theorem isFiniteOrder_def (G : Type u) [AddCommGroup G] :
    IsFiniteOrder G ↔ Finite G :=
  sorry

/-- Order dictionary of Definition 6.1.3 for finite `G`: the order of a finite abelian group, i.e.
the number of elements of its underlying set, is `Fintype.card G`. Here it is stated as the
identification of the junk-free `Nat.card G` with `Fintype.card G`; this is the reading used by
Examples 6.15–6.17 (`|Z_n| = n`, `|Z_n^*| = φ(n)`). -/
theorem order_eq_card_of_finite {G : Type u} [AddCommGroup G] [Fintype G] :
    Nat.card G = Fintype.card G :=
  sorry

/-- The order dictionary of Definition 6.1.3 in the form used to compute the order of an infinite
abelian group: an abelian group has infinite order exactly when its junk-free cardinality
`Nat.card G` takes the value `0`. This is the normal form of the source's second clause used for
`Z` in Example 6.17. -/
theorem not_isFiniteOrder_iff_card_eq_zero (G : Type u) [AddCommGroup G] :
    ¬ IsFiniteOrder G ↔ Nat.card G = 0 :=
  sorry

-- The canonical mathlib anchors behind Definition 6.1.3: the junk-free cardinality `Nat.card`, its
-- dictionary with `Fintype.card` on finite types, its value `0` on infinite types, and the
-- converse recognition of finiteness from a nonzero `Nat.card`.
#check Nat.card
#check Nat.card_eq
#check Nat.card_eq_fintype_card
#check Fintype.card_eq_nat_card
#check Nat.card_eq_zero_of_infinite
#check Nat.finite_of_card_ne_zero
#check not_finite_iff_infinite

end Ch6

end
