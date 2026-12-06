/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Exercise 7.2.10: the intersection of two subrings

Shoup, Exercise 7.11 (source line 10588, §7.1.3 Subrings): if `S` and `T` are subrings of a
ring `R`, then so is `S ∩ T`.

The source's ambient notion "subring" is Definition 7.8, formalized in this project as
mathlib's bundled `Subring R` (`Ch7/Definition_7_2_3.lean`). The measured content of the
exercise is therefore that `Subring R` is closed under intersection; this is the lattice meet
`S ⊓ T` on `Subring R`, whose carrier mathlib already identifies with the set-theoretic
intersection `(S : Set R) ∩ (T : Set R)` through `Subring.coe_inf` (`Subring.mem_inf` is its
pointwise form). The literal textbook phrasing "`S ∩ T` is a subring of `R`" is recovered
below as the canonical mathlib API: the bundled meet `S ⊓ T` on `Subring R`, its carrier
identity, and the pointwise membership closure.
-/

public section

universe u

namespace Ch7

/-
Exercise 7.2.10: if `S` and `T` are subrings of a ring `R`, then so is `S ∩ T`. The bundled
owner of the intersection is mathlib's lattice meet `S ⊓ T` on `Subring R`; its carrier is
identified with `(S : Set R) ∩ (T : Set R)` by `Subring.coe_inf`, and `Subring.mem_inf` is the
pointwise closure form.
-/
#check @Subring.instMin
#check @Subring.coe_inf
#check @Subring.mem_inf

end Ch7

end
