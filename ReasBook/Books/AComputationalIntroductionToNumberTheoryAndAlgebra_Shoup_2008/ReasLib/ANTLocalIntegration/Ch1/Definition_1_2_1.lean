/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Group.Int.Defs

/-!
# Definition 1.2.1: ideals of `ℤ`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 23.




The canonical bundled owner of this mathematics is mathlib's `Ideal ℤ` (= `Submodule ℤ ℤ`); the
bundled-ideal API (`Ideal.span`, `Ideal.span_le`, `Ideal.mem_span_singleton`, `Ideal.add_mem`,
`Ideal.mul_mem_left`, `Ideal.zero_mem`) is reused unchanged and is the layer used by the later
items of §1.2 (Proposition 1.2.2, Example 1.2.3, Theorem 1.6). The source, however, states the
notion as a set-theoretic closure condition on a subset `I : Set ℤ`, and no mathlib declaration
records that set-level characterization. This item therefore introduces the source-facing
predicate `Int.IsIdeal` together with its clause projections and the bridges
`Int.isIdeal_iff_exists_ideal` and `Int.isIdeal_iff_span` that identify it with the canonical
bundled owner. The source's immediate consequences (`0 ∈ I`, `-a ∈ I`, `a - b ∈ I`) and its
standard examples `{0}` and `ℤ` are recorded as companions.
-/

public section

namespace Int

/-- Definition 1.2.1: a set `I` of integers is an ideal of `ℤ` when `I` is non-empty and is closed
under addition and under multiplication by an arbitrary integer: `a + b ∈ I` and `a * z ∈ I` for
all `a, b ∈ I` and all `z : ℤ`. Each of these three conditions is one of the defining clauses of
the source's notion; the bundled canonical owner is `Ideal ℤ`. -/
def IsIdeal (I : Set ℤ) : Prop :=
  I.Nonempty ∧ (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧ (∀ a ∈ I, ∀ z : ℤ, a * z ∈ I)

/-- Unfolding specification for `Int.IsIdeal`: `I` is an ideal of `ℤ` exactly when it is non-empty
and closed under addition and under multiplication by an arbitrary integer. -/
theorem isIdeal_iff (I : Set ℤ) :
    IsIdeal I ↔
      I.Nonempty ∧ (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧ (∀ a ∈ I, ∀ z : ℤ, a * z ∈ I) :=
  sorry

/-- The addition-closure clause of `Int.IsIdeal`: an ideal of `ℤ` contains `a + b` whenever it
contains `a` and `b`. -/
theorem IsIdeal.add_mem {I : Set ℤ} (hI : IsIdeal I) {a b : ℤ} (ha : a ∈ I) (hb : b ∈ I) :
    a + b ∈ I :=
  sorry

/-- The multiplication-closure clause of `Int.IsIdeal`: an ideal of `ℤ` contains `a * z` whenever
it contains `a`, for every integer `z`. -/
theorem IsIdeal.mul_mem {I : Set ℤ} (hI : IsIdeal I) {a : ℤ} (ha : a ∈ I) (z : ℤ) :
    a * z ∈ I :=
  sorry

/-- Non-emptiness clause of `Int.IsIdeal`, exposed for downstream hypotheses. -/
theorem IsIdeal.nonempty {I : Set ℤ} (hI : IsIdeal I) : I.Nonempty :=
  sorry

/-- Bridge to the canonical bundled owner: a subset `I ⊆ ℤ` is an ideal of `ℤ` in the sense of
Definition 1.2.1 exactly when it is the underlying set of some ideal `J : Ideal ℤ`. The type
ascription `(J : Set ℤ)` is the coercion between the bundled structure and its carrier. -/
theorem isIdeal_iff_exists_ideal (I : Set ℤ) : IsIdeal I ↔ ∃ J : Ideal ℤ, (J : Set ℤ) = I :=
  sorry

/-- Idiomatic span form of the bridge: `I` is an ideal of `ℤ` exactly when it is already closed
under its own ideal span, i.e. `Ideal.span I = I` as subsets of `ℤ`. -/
theorem isIdeal_iff_span (I : Set ℤ) : IsIdeal I ↔ (Ideal.span I : Set ℤ) = I :=
  sorry

/-- The source's observation that every ideal of `ℤ` contains `0`: taking `a ∈ I`, one gets
`0 = a * 0 ∈ I` from the multiplication-closure clause. -/
theorem IsIdeal.zero_mem {I : Set ℤ} (hI : IsIdeal I) : (0 : ℤ) ∈ I :=
  sorry

/-- The source's observation that an ideal of `ℤ` is closed under negation: if `a ∈ I`, then
`-a = a * (-1) ∈ I`. -/
theorem IsIdeal.neg_mem {I : Set ℤ} (hI : IsIdeal I) {a : ℤ} (ha : a ∈ I) : -a ∈ I :=
  sorry

/-- The source's observation that an ideal of `ℤ` is closed under subtraction: if `a ∈ I` and
`b ∈ I`, then `a - b = a + b * (-1) ∈ I`. -/
theorem IsIdeal.sub_mem {I : Set ℤ} (hI : IsIdeal I) {a b : ℤ} (ha : a ∈ I) (hb : b ∈ I) :
    a - b ∈ I :=
  sorry

/-- The source's example: `{0}` is an ideal of `ℤ`. -/
theorem isIdeal_singleton_zero : IsIdeal ({(0 : ℤ)} : Set ℤ) :=
  sorry

/-- The source's example: the whole ring `ℤ` is an ideal of `ℤ`. -/
theorem isIdeal_univ : IsIdeal (Set.univ : Set ℤ) :=
  sorry

/-- The source's standard model of an ideal: for `a : ℤ` the set `aℤ = {a * z : z ∈ ℤ}` of
multiples of `a` is an ideal of `ℤ`. -/
theorem isIdeal_range_mul_left (a : ℤ) : IsIdeal (Set.range (fun z : ℤ ↦ a * z)) :=
  sorry

end Int

-- Canonical mathlib API underlying Definition 1.2.1: the bundled owner `Ideal ℤ` with its
-- closure laws and the generator/span API reused by the subsequent §1.2 items.
#check Ideal
#check Ideal.zero_mem
#check Ideal.add_mem
#check Ideal.mul_mem_left
#check Ideal.span
#check Ideal.span_le
#check Ideal.span_eq

end
