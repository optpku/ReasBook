/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.NonUnitalSubring.Defs

/-!
# Remark 7.2.5: subrings containing `1_R`

Some texts let a subring `S` of a ring `R` lack `1_R` and merely contain a multiplicative
identity of its own, possibly different from that of `R`. The book instead requires
`1_R ∈ S` (Definition 7.2.3), which is the simpler convention used below.

Mathlib owns both conventions: the bundled `Subring R` carries `Subring.one_mem : (1 : R) ∈ S`,
while `NonUnitalSubring R` imposes no identity condition. The forgetful map
`Subring.toNonUnitalSubring` is total, and `NonUnitalSubring.toSubring` inverts it once
`(1 : R) ∈ T` is supplied; the two round-trip lemmas below (and the `#check` block) record that
the book's restriction is exactly this pair of conversions rather than a new owner.
-/

public section

universe u

namespace Ch7

/-- Remark 7.2.5 (1): a subring `S` of a ring `R` contains the multiplicative identity `1_R`,
the convention adopted by the book in place of allowing `S` to carry its own identity. -/
theorem subring_one_mem_remark {R : Type u} [Ring R] (S : Subring R) : (1 : R) ∈ S :=
  sorry

/-- Remark 7.2.5 (2): forgetting the identity condition and adding back `1_R ∈ S` recovers a
subring `S` unchanged, so the book's convention sits exactly inside mathlib's `Subring` API. -/
theorem isSubring_iff_forget_one {R : Type u} [Ring R] (S : Subring R) :
    S.toNonUnitalSubring.toSubring (Subring.one_mem S) = S :=
  sorry

end Ch7

end

/- Remark 7.2.5: the canonical mathlib API for the two conventions on subrings — subrings
with `1_R ∈ S` and non-unital subrings without that requirement — and for the conversions
between them. -/
#check @Subring.one_mem
#check @Subring.toNonUnitalSubring
#check @NonUnitalSubring.toSubring
#check @Subring.toNonUnitalSubring_toSubring
#check @NonUnitalSubring.toSubring_toNonUnitalSubring
