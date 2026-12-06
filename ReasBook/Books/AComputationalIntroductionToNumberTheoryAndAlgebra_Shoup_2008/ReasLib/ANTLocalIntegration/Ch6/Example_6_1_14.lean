/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Finite.Perm

/-!
# Example 6.1.14: the permutation group is non-abelian for `n ≥ 3`

Shoup, Example 6.14 (item label `Example 6.1.14`): for a set of size `n ≥ 3`, the set of all
permutations with the binary operation of function composition is a non-abelian group; for
`n = 1, 2` it is an abelian group.

Translation dictionary: a set of size `n` is a finite type `α` with `Nat.card α = n`, a
permutation is an element of `Equiv.Perm α`, composition is the canonical multiplication `*`
with `(f * g) x = f (g x)`, and the group structure is mathlib's canonical
`Equiv.Perm.permGroup` instance. Abelianness is stated as `IsMulCommutative (Equiv.Perm α)`,
non-abelianness as its negation, matching mathlib's classification
`Equiv.Perm.isMulCommutative_iff_card_le_two`.
-/

public section

open Equiv

namespace Ch6

-- Example 6.1.14 (1): for every type `α`, the permutations of `α` under composition form the
-- canonical group `Equiv.Perm.permGroup`.
#check @Equiv.Perm.permGroup

/-- Example 6.1.14 (2): for a set of size `n ≥ 3`, the permutations of `α` under composition
are a non-abelian group, i.e. `Equiv.Perm α` with the canonical composition group is not
abelian. -/
theorem not_isMulCommutative_of_three_le_card {α : Type u} [Finite α]
    (h : 3 ≤ Nat.card α) : ¬ IsMulCommutative (Equiv.Perm α) :=
  sorry

/-- Example 6.1.14 (3): for a set of size `n = 1` or `n = 2`, all permutations of `α` under
composition commute, i.e. `Equiv.Perm α` with the canonical composition group is abelian. -/
theorem isMulCommutative_of_card_le_two {α : Type u} [Finite α]
    (h : Nat.card α ≤ 2) : IsMulCommutative (Equiv.Perm α) :=
  sorry

-- Example 6.1.14 (4): the exact finite classification (mathlib): for a finite type `α`, the
-- permutation group under composition is abelian exactly when `α` has at most two elements.
#check @Equiv.Perm.isMulCommutative_iff_card_le_two

end Ch6

end
