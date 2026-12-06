/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Field.IsField
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_2_19_IntSubring

/-!
# Example 7.2.19: subrings of integral domains, and subrings of fields that are not fields

Shoup (carried under this item's label `Example 7.2.19`): every subring of an integral domain is
itself an integral domain, but a subring of a field need not be a field; the subring `ℤ` of `ℚ` is a
counter-example.

Mathlib already owns the first halves: `Subring R` is the bundled owner of "subring of `R`", and the
`IsDomain s` instance for `[Ring R] [IsDomain R]` is registered for every `s : Subring R`; it is
not redeclared here. The counter-example reuses the concrete subring
`Ch7.intSubringRat : Subring ℚ`, owned by the foundation module
`Ch7.Example_7_2_19_IntSubring`, the range of the canonical embedding
`Int.castRingHom ℚ : ℤ →+* ℚ`. "Is a field" is the data-free predicate `IsField`, and "`ℤ` is not
a field" is witnessed by the integer `2`, which has no multiplicative inverse in `ℤ`.
-/

public section

universe u

namespace Ch7

/-- **Example 7.2.19 (1)**: every subring of an integral domain is itself an integral domain. In
Lean, for a ring `R` that is an integral domain, the bundled subring `s : Subring R` is
again an integral domain. -/
theorem example_7_2_19_subring_isDomain {R : Type u} [Ring R] [IsDomain R] (s : Subring R) :
    IsDomain s :=
  sorry

/-- **Example 7.2.19 (2)**: the subring `ℤ` of `ℚ` — the concrete subring
`intSubringRat : Subring ℚ` — is not a field, so a subring of a field need not be
a field. -/
theorem example_7_2_19_int_subring_not_field : ¬ IsField intSubringRat :=
  sorry

/-- **Example 7.2.19 (3)**: the counter-example is nonetheless an integral domain, which is the
source's general assertion (1) applied to the subring `ℤ ≤ ℚ`. -/
theorem example_7_2_19_int_subring_isDomain : IsDomain intSubringRat :=
  sorry

end Ch7

end
