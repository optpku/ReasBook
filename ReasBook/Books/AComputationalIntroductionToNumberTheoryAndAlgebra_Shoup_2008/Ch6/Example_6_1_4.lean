/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Group.Basic

/-!
# Example 6.1.4: `ℤ` under multiplication is not an abelian group

Shoup, Example 6.4 (carried under this item's label `Example 6.1.4`): the integers under
multiplication do not form an abelian group, since inverses exist only for `± 1`. The chapter
uses the bundled notion of an abelian group from Definition 6.1.1, spelled `AddCommGroup`
additively; since the source operation is multiplication, the corresponding multiplicative
class is mathlib's `CommGroup` (there is no `AbelianGroup` identifier in this environment).

Translation. Bare existence of a `CommGroup ℤ` structure is not the source claim: `ℤ` can be
transported from another group to carry an unrelated group
multiplication. The main statement therefore
fixes the canonical multiplication `Int.instMonoid` and asserts that no abelian group structure
has that same multiplication. The obstruction is the source's own reason: the multiplicative
units of `ℤ` are exactly `1` and `-1`, as recorded by mathlib's `Int.isUnit_iff`.
-/

public section

/-- Example 6.1.4: the integers `ℤ` under the usual multiplication do not form an abelian group:
no `CommGroup ℤ` structure restricts to the canonical monoid `Int.instMonoid`. -/
theorem intMul_not_abelianGroup :
    ¬ ∃ G : CommGroup ℤ, G.toMonoid = Int.instMonoid := sorry

/-- Bridge to the source's stated reason: an integer has a multiplicative inverse exactly when it
is `1` or `-1`. This restates mathlib's `Int.isUnit_iff` in the vocabulary of `(ℤ, *)`. -/
theorem intMul_isUnit_iff (u : ℤ) : IsUnit u ↔ u = 1 ∨ u = -1 := sorry

/-- Canonical multiplicative-unit API underlying `intMul_isUnit_iff`; cf. Example 6.1.4. -/
example : ∀ {u : ℤ}, IsUnit u ↔ u = 1 ∨ u = -1 := fun {_} ↦ Int.isUnit_iff

end
