/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_3_2
public import Mathlib.GroupTheory.Coset.Defs
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch6.Notation_6_3_2

/-!
# Theorem 6.3.4: congruence modulo `H` is compatible with addition

Shoup, Theorem 6.16 (labelled Theorem 6.3.4 here), section 6.3: if `G` is an abelian group and
`H` is a subgroup of `G`, then for all `a, a', b, b' : G`, from `a ≡ a' (mod H)` and
`b ≡ b' (mod H)` it follows that `a + b ≡ a' + b' (mod H)`.

Translation. The congruence is the project predicate `Ch6.AddCongruentMod H x y` (`x - y ∈ H`).
The elementwise statement is the labelled main theorem; the quotient-class equality
`[a + b]_H = [a' + b']_H` is a companion view, the unambiguity of coset addition.
-/

@[expose] public section

open Ch6

universe u

namespace Ch6

/-- Theorem 6.3.4: for an abelian group `G`, a subgroup `H`, and `a, a', b, b' : G`, if
`a ≡ a' (mod H)` and `b ≡ b' (mod H)`, then `a + b ≡ a' + b' (mod H)`. -/
theorem addCongruentMod_add {G : Type u} [AddCommGroup G] (H : AddSubgroup G) {a a' b b' : G}
    (ha : AddCongruentMod H a a') (hb : AddCongruentMod H b b') :
    AddCongruentMod H (a + b) (a' + b') :=
  by
    change a - a' ∈ H at ha
    change b - b' ∈ H at hb
    change (a + b) - (a' + b') ∈ H
    rw [add_sub_add_comm]
    exact H.add_mem ha hb

/-- Companion view of Theorem 6.3.4: congruent summands give equal cosets of the sum,
`[a + b]_H = [a' + b']_H` in the quotient `G ⧸ H`; this is the unambiguity of the addition of
cosets defined by `[a]_H + [b]_H := [a + b]_H`. -/
theorem mk'_add_eq_mk'_add {G : Type u} [AddCommGroup G] (H : AddSubgroup G) {a a' b b' : G}
    (ha : AddCongruentMod H a a') (hb : AddCongruentMod H b b') :
    (QuotientAddGroup.mk (a + b) : G ⧸ H) = QuotientAddGroup.mk (a' + b') :=
  by
    apply Quotient.sound
    change QuotientAddGroup.leftRel H (a + b) (a' + b')
    rw [QuotientAddGroup.leftRel_apply, add_comm, ← sub_eq_add_neg, ← neg_sub (a + b) (a' + b')]
    apply H.neg_mem
    simpa only [add_sub_add_comm] using H.add_mem ha hb

end Ch6

end
