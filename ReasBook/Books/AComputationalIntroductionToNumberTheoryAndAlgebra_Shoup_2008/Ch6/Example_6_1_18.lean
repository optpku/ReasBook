/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_1_3
public import Mathlib.Data.Fintype.EquivFin

/-!
# Example 6.1.18: the additive group of integers has infinite order

Shoup, Example 6.17 (item label `Example 6.1.18`): the additive group `ℤ` has infinite order.

In the vocabulary of Definition 6.1.3 (`Ch6.IsFiniteOrder`), infinite order means that the carrier
`ℤ` is not finite. The canonical owner of this fact is mathlib's instance `Int.infinite :
Infinite ℤ`, which the dictionary `Ch6.not_isFiniteOrder_iff_infinite` reads as the group-order
statement below.
-/

public section

namespace Ch6

/- Example 6.1.18: the additive group `ℤ` has infinite order, i.e. it does not have finite order
in the sense of Definition 6.1.3. This is the group-order reading of mathlib's `Int.infinite`. -/
#check (Ch6.not_isFiniteOrder_iff_infinite ℤ).mpr Int.infinite

-- Canonical owners behind the statement: the infinite-carrier instance for `ℤ` and the `Nat.card`
-- normal form.
#check Int.infinite
#check Nat.card_eq_zero_of_infinite

end Ch6
