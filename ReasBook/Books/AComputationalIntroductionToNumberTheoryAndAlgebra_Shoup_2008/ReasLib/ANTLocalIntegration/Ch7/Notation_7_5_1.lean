/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Span

/-!
# Notation 7.5.1: the principal ideal `aR = Ra` in a commutative ring

Shoup, §7.3 ideals and quotient rings, immediately after Theorem 7.17 and the principal-ideal
definition: since `R` is commutative, one could also write the ideal
`aR = {a * r | r ∈ R}` as `Ra = {r * a | r ∈ R}`. No new object is introduced: both spellings
describe the same subset of `R`, whose canonical mathlib owner is the singleton span
`Ideal.span ({a} : Set R)`.

The labeled main entry is `Ch7.notation_7_5_1_setOf_mul_eq_setOf_mul_comm`, the swapped-product
set identity. The containment of the generator and the existential membership normal form of the
source's set builder `{a * r | r ∈ R}` are non-label helper facts about the singleton span, and
the trailing `#check` block gives canonical-owner reference checks. The "smallest ideal
containing `a`" phrasing of the same paragraph is
owned by `Ch7.Definition_7_5_2`.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

/-- Notation 7.5.1. For `a` in a commutative ring `R`, the source's ideal spelled
`aR = {a * r | r ∈ R}` equals its alternative spelling `Ra = {r * a | r ∈ R}`: swapping the
order of the two factors leaves the set of multiples of `a` unchanged. -/
theorem notation_7_5_1_setOf_mul_eq_setOf_mul_comm {R : Type u} [CommRing R] (a : R) :
    {x : R | ∃ r : R, a * r = x} = {x : R | ∃ r : R, r * a = x} :=
  sorry

/-- Helper: generator containment. The element `a` itself belongs to the ideal `aR = Ra`, since
`a = a * 1`; equivalently `a` lies in the singleton span `Ideal.span {a}`. -/
theorem notation_7_5_1_mem_span_self {R : Type u} [CommRing R] (a : R) :
    a ∈ Ideal.span ({a} : Set R) :=
  sorry

/-- Helper: membership normal form for the source set builder. Membership in the principal ideal
`aR` is the source's set-builder form: `x ∈ Ideal.span {a}` iff `x = a * r` for some `r : R`.
Combined with `aR = Ra`, the same holds with `x = r * a`, i.e. for the spelling `Ra`. -/
theorem notation_7_5_1_mem_span_iff_exists_mul {R : Type u} [CommRing R] (a x : R) :
    x ∈ Ideal.span ({a} : Set R) ↔ ∃ r : R, a * r = x :=
  sorry

end Ch7

end

-- Canonical-owner reference checks. The labeled main entry `Notation 7.5.1` is the theorem
-- `Ch7.notation_7_5_1_setOf_mul_eq_setOf_mul_comm`; both spellings `aR` and `Ra` are the canonical
-- singleton span of `a`, so this item identifies an existing mathlib owner rather than a
-- new object.
#check @Ideal.span
#check @Ideal.mem_span_singleton'
#check @Ch7.notation_7_5_1_setOf_mul_eq_setOf_mul_comm
#check @Ch7.notation_7_5_1_mem_span_self
#check @Ch7.notation_7_5_1_mem_span_iff_exists_mul
