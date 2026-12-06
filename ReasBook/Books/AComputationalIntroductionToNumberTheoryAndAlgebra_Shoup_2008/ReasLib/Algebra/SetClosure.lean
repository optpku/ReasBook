/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Basic

/-!
# Subsets closed under a binary operation

For a binary operation `op : S → S → S` on a type `S`, a subset `S' ⊆ S` is closed under `op`
when `op a b ∈ S'` for all `a, b ∈ S'`. The operation is an explicit raw function, so no
associativity, commutativity, identity, or typeclass structure is required.
-/

public section

namespace Set

/-- A subset `S'` is closed under the binary operation `op` when `op a b ∈ S'` for all
`a, b ∈ S'`. -/
def IsClosedUnder (op : S → S → S) (S' : Set S) : Prop :=
  ∀ a, a ∈ S' → ∀ b, b ∈ S' → op a b ∈ S'

/-- A subset `S'` is closed under `op` exactly when `op a b ∈ S'` for every `a, b ∈ S'`. -/
theorem isClosedUnder_iff (op : S → S → S) (S' : Set S) :
    IsClosedUnder op S' ↔ ∀ a ∈ S', ∀ b ∈ S', op a b ∈ S' :=
  sorry

/-- Closure under a binary operation passes to subsets: if `S'` is closed under `op` and
`T ⊆ S'`, then `T` is closed under `op`. -/
theorem IsClosedUnder.mono {op : S → S → S} {S' T : Set S}
    (h : IsClosedUnder op S') (hTS : T ⊆ S') : IsClosedUnder op T :=
  sorry

/-- The whole carrier `Set.univ` is closed under every binary operation on `S`. -/
theorem isClosedUnder_univ (op : S → S → S) : IsClosedUnder op (Set.univ : Set S) :=
  sorry

/-- The intersection of two subsets closed under `op` is closed under `op`. -/
theorem IsClosedUnder.inter {op : S → S → S} {S' T : Set S}
    (hS : IsClosedUnder op S') (hT : IsClosedUnder op T) :
    IsClosedUnder op (S' ∩ T) :=
  sorry

/-- For the multiplication operation of a type with `Mul S`, a subset `S'` is closed under
multiplication exactly when `a * b ∈ S'` for all `a, b ∈ S'`. -/
theorem isClosedUnder_mul_iff (S' : Set S) [Mul S] :
    IsClosedUnder (fun a b : S => a * b) S' ↔ ∀ a ∈ S', ∀ b ∈ S', a * b ∈ S' :=
  sorry

end Set
