/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_3_2

/-!
# Definition 6.3.1: the congruence `a ≡ b (mod H)`

Shoup, section 6.3: for an additive group `G` and a subgroup `H`, `a ≡ b (mod H)` means `a - b ∈ H`;
equivalently `a = b + h` for some `h ∈ H`. This file records the source-facing definitional entry
for the congruence and its presentations, reusing the canonical owners that already exist: the
mathlib coset relation `QuotientGroup.rightRel` (and its additive image `QuotientAddGroup.rightRel`)
and the project predicates `Ch6.AddCongruentMod` / `Ch6.IsCongruentMod`, which are declared in
`Ch6/Notation_6_3_2.lean`.
-/

public section

universe u

namespace Ch6

-- Definition 6.3.1: Let `G` be an abelian group and `H` a subgroup of `G`. For `a, b ∈ G`, we write
-- `a ≡ b (mod H)` if `a - b ∈ H`; in other words `a ≡ b (mod H)` if and only if `a = b + h` for
-- some `h ∈ H`. The additive congruence is `Ch6.AddCongruentMod`, with canonical Setoid owner
-- `QuotientGroup.rightRel`; the multiplicative presentation is `Ch6.IsCongruentMod`.
#check @Ch6.AddCongruentMod
#check @Ch6.addCongruentMod_iff
#check @Ch6.addCongruentMod_iff_rightRel
#check @Ch6.IsCongruentMod
#check @QuotientAddGroup.rightRel

/-- Definition 6.3.1 (second presentation): `a ≡ b (mod H)` holds exactly when `a = b + h` for some
`h ∈ H`, the source's "in other words" characterization of the additive congruence. -/
theorem addCongruentMod_eq_add_iff {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (a b : G) :
    AddCongruentMod H a b ↔ ∃ h ∈ H, a = b + h :=
  sorry

end Ch6

end
