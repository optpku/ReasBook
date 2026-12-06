/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_2_3

/-!
# Definition 7.2.4: extension rings

Shoup, §7.1.3 (source line ~10519), immediately after the definition of subrings: "One may also
call `R` an extension ring of `S`." The item is a terminology convention attached to the subring
definition, not a new mathematical object: an extension ring of `S` is nothing but a ring `R` in
which `S` sits as a `Subring R`, recorded by the canonical injective ring homomorphism
`Subring.subtype S : S →+* R`.

No new owner is introduced. The existing bridge `Ch7.subring_subtype_injective` (Definition
7.2.3 (7)) already states this content, and the labeled check block below records the reusable
surface.
Since Chapter 7 works with not necessarily commutative rings, no `Algebra S R` structure is used.
-/

#check @Subring
#check @Subring.subtype
#check @Subring.subtype_injective
#check @Ch7.subring_toRing
#check @Ch7.subring_subtype_injective

-- Definition 7.2.4: one may also call `R` an extension ring of `S`, formalized by the canonical
-- injective inclusion `Subring.subtype S : S →+* R` and its companion API above.
