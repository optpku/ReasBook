/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Complex.Basic

/-!
# Example 7.2.11: `ℚ`, `ℝ`, and `ℂ` are fields and hence integral domains

Shoup, Example 7.20 (carried under this item's label `Example 7.2.11`): the rings `ℚ`, `ℝ`, and `ℂ`
are fields, and consequently are also integral domains. The "hence" is the §7.1.2 observation that
every field is an integral domain.

No new owner is introduced. The three carriers and both of their structures are owned by mathlib:
`Field ℚ`, `Field ℝ`, `Field ℂ` are the registered instances `Rat.instField`, `Real.instField`,
`Complex.instField`, and `IsDomain K` for a field `K` is furnished by the canonical instance
`Field.isDomain`. The bridge lemmas below only re-expose these shipped owners in the source's own
phrasing; nothing new is asserted about them.
-/

public section

namespace Ch7

universe u

/-- Example 7.2.11 (1): `ℚ` is an integral domain. This is the source's "hence" clause for the
rational numbers, stated through mathlib's data-free `IsDomain` predicate on the fixed carrier `ℚ`.
The canonical owners remain `Rat.instField` together with `Field.isDomain`, which this bridge
exposes as a named theorem. -/
theorem example_7_2_11_rat_isDomain : IsDomain ℚ :=
  sorry

/-- Example 7.2.11 (2): `ℝ` is an integral domain. This is the source's "hence" clause for the real
numbers, stated through mathlib's data-free `IsDomain` predicate on the fixed carrier `ℝ`. The
canonical owners remain `Real.instField` together with `Field.isDomain`, which this bridge exposes
as a named theorem. -/
theorem example_7_2_11_real_isDomain : IsDomain ℝ :=
  sorry

/-- Example 7.2.11 (3): `ℂ` is an integral domain. This is the source's "hence" clause for the
complex numbers, stated through mathlib's data-free `IsDomain` predicate on the fixed carrier `ℂ`.
The canonical owners remain `Complex.instField` together with `Field.isDomain`, which this bridge
exposes as a named theorem. -/
theorem example_7_2_11_complex_isDomain : IsDomain ℂ :=
  sorry

/-- Example 7.2.11 (4): the general "hence" step behind the example: every field is an integral
domain, i.e. for an arbitrary carrier `K` with `[Field K]` one has `IsDomain K`. This recovers
clauses (1)–(3) as the cases `K = ℚ`, `ℝ`, `ℂ`, and is named here as a theorem; the canonical owner
of the fact is mathlib's priority-100 instance `Field.isDomain`, which is deliberately not shadowed
or re-registered. -/
theorem example_7_2_11_field_isDomain (K : Type u) [Field K] : IsDomain K :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Example 7.2.11, plus the source-facing bridge lemmas.
#check @IsDomain
#check @Rat.instField
#check @Real.instField
#check @Complex.instField
#check @Field.isDomain
#check @isDomain_iff_noZeroDivisors_and_nontrivial
#check @Ch7.example_7_2_11_rat_isDomain
#check @Ch7.example_7_2_11_real_isDomain
#check @Ch7.example_7_2_11_complex_isDomain
#check @Ch7.example_7_2_11_field_isDomain
