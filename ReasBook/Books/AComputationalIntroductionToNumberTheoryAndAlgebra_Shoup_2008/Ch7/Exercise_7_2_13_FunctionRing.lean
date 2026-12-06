/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Connected.Basic

/-!
# Function rings and their units (Exercise 7.2.13)

Reusable primitive API for the ring `Map(𝕜, 𝕜) = (𝕜 → 𝕜)` of functions on a linearly ordered
field `𝕜` with pointwise operations (Shoup, Example 7.8) and for its subring `𝒞` of continuous
functions (Shoup, Exercise 7.15).

The source records two facts that later items reuse:

* the unit group `Map(𝕜, 𝕜)∗` is exactly the set of functions that never vanish, which is
  mathlib's pointwise unit criterion `Pi.isUnit_iff` specialized to a `GroupWithZero`;
* the same classification holds for the units of the bundled continuous-function subring
  `continuousSubring 𝕜 𝕜`, and those units are everywhere positive or everywhere negative,
  since a continuous sign-changing function would vanish by connectedness of `𝕜`.

This module owns the pointwise unit vocabulary so later chapters can import it directly
without importing the full source-facing exercise file.
-/

public section

namespace Ch7

variable (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
  [IsTopologicalRing 𝕜]

/-- Units of the ring `Map(𝕜, 𝕜) = (𝕜 → 𝕜)` of functions with pointwise operations are
exactly the functions that never vanish. This is mathlib's pointwise unit criterion
`Pi.isUnit_iff` combined with `isUnit_iff_ne_zero` at each point. -/
theorem functionRing_isUnit_iff_forall_ne_zero (f : 𝕜 → 𝕜) : IsUnit f ↔ ∀ x, f x ≠ 0 :=
  sorry

/-- Units of the ring of continuous functions `continuousSubring 𝕜 𝕜` are exactly the
continuous functions that never vanish. The forward direction reads pointwise vanishing
through the ambient function ring; the reverse direction constructs an explicit inverse, using
that a nowhere-vanishing continuous function has continuous reciprocal. -/
theorem continuousSubring_isUnit_iff_forall_ne_zero (f : continuousSubring 𝕜 𝕜) :
    IsUnit f ↔ ∀ x, (f : 𝕜 → 𝕜) x ≠ 0 :=
  sorry

/-- A unit of the ring of continuous functions `continuousSubring 𝕜 𝕜` is either everywhere
positive or everywhere negative. Since `f` is a unit it never vanishes, and a continuous
function on the connected space `𝕜` taking values on both sides of `0` would have to vanish. -/
theorem continuousSubring_isUnit_pos_or_neg (f : continuousSubring 𝕜 𝕜) (hf : IsUnit f) :
    (∀ x, 0 < (f : 𝕜 → 𝕜) x) ∨ ∀ x, (f : 𝕜 → 𝕜) x < 0 :=
  sorry

end Ch7

end
