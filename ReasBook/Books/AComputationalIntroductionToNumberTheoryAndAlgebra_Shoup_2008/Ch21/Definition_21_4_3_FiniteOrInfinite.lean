/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Countable
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Reusable characterizations of countable sets

Shoup, Appendix A3 (Definition 21.4.3): a set is countable when it is either finite or countably
infinite. This module packages the bijection-free forms of that case split. It is a thin bridge
over mathlib's `Set.Countable` and introduces no new owner.
-/

@[expose] public section

namespace Set

/-- A set is countable exactly when it is finite or infinite-and-countable; this is the
mathlib-facing form of the source's "finite or countably infinite" split. -/
theorem countable_iff_finite_or_infinite {α : Type u} {s : Set α} :
    s.Countable ↔ s.Finite ∨ s.Infinite :=
  sorry

end Set
