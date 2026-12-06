/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The unit set `Zₙ*` (source §10.2, Definition 10.1.2)

Foundation for `**Definition 10.1.2.**`. The source's `Lₙ` itself and the source's honest-range
inclusion `Lₙ ⊆ Zₙ*` (and the source's `Lₙ` in its `ertSet` spelling) are owned by the
source-facing file `Ch10/Definition_10_1_2.lean`, which imports this module. Here we own the reusable unit-set owner `Ch10.unitSet`, the source's `Zₙ*`
read as a subset of the shared carrier `Set (ZMod n)`.
-/

@[expose] public section

namespace Ch10

/-- The source's `Zₙ*` (Shoup §10.2), the group of units of `ZMod n` read as a subset of the shared
carrier `Set (ZMod n)`: `unitSet n = { a : ZMod n | IsUnit a }`. This names the inline unit-set
spelling `{ a : ZMod n | IsUnit a }` used across §10.2 (`Ch10.Definition_10_1_1_Nonzero`,
`Ch10.Definition_10_1_3_Carmichael`, and the labeled inclusion `Ch10.ertSet_subset_units`). -/
abbrev unitSet (n : ℕ) : Set (ZMod n) :=
  {a | IsUnit a}

/-- Membership specification for the source's `Zₙ*`: a residue `a` lies in `unitSet n` if and only
if `a` is a unit. This is the intended public surface for the unit-set owner; downstream statements
use it rather than unfolding the set-builder. -/
theorem mem_unitSet (n : ℕ) (a : ZMod n) :
    a ∈ unitSet n ↔ IsUnit a :=
  Iff.rfl

end Ch10

end
