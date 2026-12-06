/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Data.Real.Basic

/-!
# Example 7.2.4: every non-zero real is a unit, hence `ℝ` is a field

No new owner is introduced. "Unit of `ℝ`" is mathlib's `IsUnit` predicate on a raw element, with
the inverse supplied by the ambient `Field` structure, and "`ℝ` is a field" is the canonical
`Field ℝ` instance together with the data-free `IsField` predicate. The canonical owners
`isUnit_iff_ne_zero` and `Field.toIsField` (from `Real.instField`) are reused directly through the
check-only bridge below.
-/

public section

/-
Example 7.2.4: every non-zero element of `ℝ` is a unit (clause 1), hence `ℝ` is a field
(clause 2).

Clause 1: for every `x : ℝ`, if `x ≠ 0` then `IsUnit x`; equivalently `IsUnit x ↔ x ≠ 0`.
Clause 2: `ℝ` carries the canonical `Field` structure, and the data-free predicate `IsField ℝ`
holds (non-trivial, commutative, every non-zero element invertible).
-/
#check (fun x (hx : x ≠ 0) => isUnit_iff_ne_zero.2 hx : ∀ x : ℝ, x ≠ 0 → IsUnit x)
#check (fun x : ℝ => (isUnit_iff_ne_zero (G₀ := ℝ) (a := x) : IsUnit x ↔ x ≠ 0))
#check (Field.toIsField ℝ : IsField ℝ)

end
