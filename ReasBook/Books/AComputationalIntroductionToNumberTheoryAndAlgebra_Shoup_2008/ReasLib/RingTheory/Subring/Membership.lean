/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Subring.Defs

/-!
# Membership criteria for subrings

For a ring `R`, the bundled type `Subring R` collects the subsets of `R` that contain `1` and are
closed under addition, negation, and multiplication. This module records that criterion for a
prescribed carrier: a subset `S : Set R` is the carrier of some bundled subring if and only if it
satisfies the membership conditions.
-/

public section

universe u

namespace ReasLib

/-- A subset `S` of a ring `R` is the carrier of some bundled subring,
`∃ T : Subring R, (T : Set R) = S`, if and only if `1_R ∈ S` and, for all `a, b ∈ S`, the
elements `a + b`, `-a`, and `a * b` all lie in `S`. -/
theorem exists_subring_coe_eq_iff {R : Type u} [Ring R] (S : Set R) :
    (∃ T : Subring R, (T : Set R) = S) ↔
      (1 : R) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S ∧ -a ∈ S ∧ a * b ∈ S :=
  sorry

end ReasLib

end
