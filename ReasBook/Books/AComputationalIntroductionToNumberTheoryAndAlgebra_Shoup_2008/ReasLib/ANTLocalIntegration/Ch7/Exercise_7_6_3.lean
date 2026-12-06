/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Equiv

/-!
# Exercise 7.6.3: "is isomorphic to" is an equivalence relation on rings

Shoup, Exercise 7.48 (carried under this item's label `Exercise 7.6.3`): the "is isomorphic to"
relation `≅` on rings is an equivalence relation. That is, for all rings `R₁, R₂, R₃`:

(a) `R₁ ≅ R₁` (reflexivity);
(b) `R₁ ≅ R₂` implies `R₂ ≅ R₁` (symmetry);
(c) `R₁ ≅ R₂` and `R₂ ≅ R₃` implies `R₁ ≅ R₃` (transitivity).

Translation. The source's `R ≅ S` for rings is the bundled ring isomorphism `R ≃+* S`
(`RingEquiv`), and its propositional reading "there is a ring isomorphism" is
`Nonempty (R ≃+* S)`. The three clauses are exactly the canonical mathlib facts
`RingEquiv.refl` (reflexivity), `RingEquiv.symm` (symmetry), and `RingEquiv.trans`
(transitivity).
-/

public section

universe u v w

namespace Ch7

/-- Exercise 7.6.3 (1): reflexivity of `≅` on rings: `R₁ ≅ R₁`, i.e. `Nonempty (R₁ ≃+* R₁)`,
witnessed by the identity isomorphism `RingEquiv.refl R₁`. -/
theorem exercise_7_6_3_reflexive {R₁ : Type u} [Ring R₁] :
    Nonempty (R₁ ≃+* R₁) :=
  sorry

/-- Exercise 7.6.3 (2): symmetry of `≅` on rings: `R₁ ≅ R₂` implies `R₂ ≅ R₁`, i.e. from a ring
isomorphism `e : R₁ ≃+* R₂` obtain `Nonempty (R₂ ≃+* R₁)`, witnessed by the inverse isomorphism
`e.symm`. -/
theorem exercise_7_6_3_symmetric {R₁ : Type u} {R₂ : Type v} [Ring R₁] [Ring R₂]
    (e : R₁ ≃+* R₂) : Nonempty (R₂ ≃+* R₁) :=
  sorry

/-- Exercise 7.6.3 (3): transitivity of `≅` on rings: `R₁ ≅ R₂` and `R₂ ≅ R₃` imply `R₁ ≅ R₃`,
i.e. from ring isomorphisms `e₁ : R₁ ≃+* R₂` and `e₂ : R₂ ≃+* R₃` obtain
`Nonempty (R₁ ≃+* R₃)`, witnessed by the composite `e₁.trans e₂`. -/
theorem exercise_7_6_3_transitive {R₁ : Type u} {R₂ : Type v} {R₃ : Type w}
    [Ring R₁] [Ring R₂] [Ring R₃]
    (e₁ : R₁ ≃+* R₂) (e₂ : R₂ ≃+* R₃) : Nonempty (R₁ ≃+* R₃) :=
  sorry

end Ch7

-- Canonical mathlib owners reused by Exercise 7.6.3: the bundled ring isomorphism `≃+*` and its
-- reflexivity/symmetry/transitivity operations realizing clauses (1)/(2)/(3).
#check @RingEquiv.refl
#check @RingEquiv.symm
#check @RingEquiv.trans
#check @Ch7.exercise_7_6_3_reflexive
#check @Ch7.exercise_7_6_3_symmetric
#check @Ch7.exercise_7_6_3_transitive
