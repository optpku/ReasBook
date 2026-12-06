/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Remark 7.5.5: `I = R` gives the trivial quotient ring

Shoup, §7.3 Ideals and quotient rings (source line ~11290), the closing note of Definition 7.5.5:

> Finally, note that if `I = R`, then `R/I` is the trivial ring.

Mathlib owns this degenerate quotient as the `Subsingleton`/`0 = 1` characterization of the
quotient ring `R ⧸ I`: `Ideal.Quotient.subsingleton_iff : Subsingleton (R ⧸ I) ↔ I = ⊤` and its
`0 = 1` companion `Ideal.Quotient.zero_eq_one_iff`. The source's "`I = R`" is the whole ideal
`⊤ : Ideal R`, and "`R/I` is the trivial ring" is `Subsingleton (R ⧸ I)`.

Following the decision ladder, the mathlib owner is reused rather than redefined; the source-facing
entry below is a thin check-only bridge to the canonical owner.
-/

public section

universe u

section

variable {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided]

/-
Remark 7.5.5. If the ideal `I` is the whole ring `R`, that is `I = ⊤` in the canonical whole-ideal
form (the source's `I = R`), then the quotient ring `R ⧸ I` is the trivial ring, stated as
`Subsingleton (R ⧸ I)`. This is the directed reading of the remark through
`Ideal.Quotient.subsingleton_iff`.
-/
#check (Ideal.Quotient.subsingleton_iff : Subsingleton (R ⧸ I) ↔ I = ⊤)

/-
The trivial-ring presentation of the quotient as `0 = 1`, via
`Ideal.Quotient.zero_eq_one_iff`.
-/
#check (Ideal.Quotient.zero_eq_one_iff : (0 : R ⧸ I) = 1 ↔ I = ⊤)

/-
The contrapositive form: the quotient is nontrivial exactly when the ideal is proper, via
`Ideal.Quotient.nontrivial_iff`.
-/
#check (Ideal.Quotient.nontrivial_iff : Nontrivial (R ⧸ I) ↔ I ≠ ⊤)

end

end
