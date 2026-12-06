/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Proposition_7_5_1_Closure

/-!
# Proposition 7.5.1: elementwise characterization of ideals

Shoup, §7.3 Ideals and quotient rings: a non-empty subset `I` of a commutative ring `R` is an
ideal of `R` if and only if for all `a, b ∈ I` and `r ∈ R` we have `a + b ∈ I`, `-a ∈ I`, and
`a * r ∈ I`.

Mathlib owns ideals as the bundled type `Ideal R`. The labeled theorem `Ideal.isIdealSet_iff`
states the set-level characterization through the predicate `Ideal.IsIdealSet`; the concrete
construction `Ideal.ofSet` from the closure hypotheses, the set predicate owner, and its
membership/coercion API live in `Ch7/Proposition_7_5_1_Closure.lean`. All theorem bodies are
`:= sorry`: this is the statement stage.
-/

@[expose] public section

universe u

namespace Ideal

/-- Proposition 7.5.1. A subset `I` of a commutative ring `R` is the carrier of an ideal if and
only if `I` is non-empty and closed under addition, negation, and right multiplication by every
element of `R`. -/
theorem isIdealSet_iff {R : Type u} [CommRing R] (I : Set R) :
    IsIdealSet I ↔ I.Nonempty ∧ (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧
      (∀ a ∈ I, -a ∈ I) ∧ (∀ a ∈ I, ∀ r : R, a * r ∈ I) :=
  sorry

/-- A bundled ideal carrier satisfies the four source clauses of Proposition 7.5.1: the backward
direction, made explicit for an `Ideal R`. -/
theorem isIdealSet_iff_coe {R : Type u} [CommRing R] (J : Ideal R) :
    (J : Set R).Nonempty ∧ (∀ a ∈ (J : Set R), ∀ b ∈ (J : Set R), a + b ∈ (J : Set R)) ∧
      (∀ a ∈ (J : Set R), -a ∈ (J : Set R)) ∧
      (∀ a ∈ (J : Set R), ∀ r : R, a * r ∈ (J : Set R)) :=
  sorry

/-- The carrier of `Ideal.ofSet` is an ideal set, matching the source's construction direction. -/
theorem isIdealSet_ofSet_iff {R : Type u} [CommRing R] (I : Set R) (hne : I.Nonempty)
    (hadd : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) (hneg : ∀ a ∈ I, -a ∈ I)
    (hmul : ∀ a ∈ I, ∀ r : R, a * r ∈ I) :
    IsIdealSet ((ofSet I hne (fun a ha b hb ↦ hadd a ha b hb) hneg hmul : Ideal R) : Set R) :=
  sorry

/-- Elements of the carrier of `Ideal.ofSet` are exactly the elements of the source subset `I`. -/
theorem mem_ofSet_iff {R : Type u} [CommRing R] (I : Set R) (hne : I.Nonempty)
    (hadd : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) (hneg : ∀ a ∈ I, -a ∈ I)
    (hmul : ∀ a ∈ I, ∀ r : R, a * r ∈ I) (x : R) :
    x ∈ ((ofSet I hne (fun a ha b hb ↦ hadd a ha b hb) hneg hmul : Ideal R) : Set R) ↔ x ∈ I :=
  sorry

/-- In the presence of non-emptiness and right multiplication closure, closure under negation is
redundant: `-a = a * (-1)`. -/
theorem neg_mem_of_mul_mem {R : Type u} [CommRing R] (I : Set R) (hne : I.Nonempty)
    (hmul : ∀ a ∈ I, ∀ r : R, a * r ∈ I) :
    ∀ a ∈ I, -a ∈ I :=
  sorry

/-- With the redundancy of the negation clause, membership in an ideal set reduces to
non-emptiness, additive closure, and right multiplication closure. -/
theorem isIdealSet_iff_nonempty_add_mul {R : Type u} [CommRing R] (I : Set R) :
    IsIdealSet I ↔ I.Nonempty ∧ (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧
      (∀ a ∈ I, ∀ r : R, a * r ∈ I) :=
  sorry

/-- An ideal set is non-empty, so the empty set is not the carrier of an ideal: the non-emptiness
side condition of Proposition 7.5.1 cannot be dropped. -/
theorem nonempty_of_isIdealSet {R : Type u} [CommRing R] (I : Set R) (h : IsIdealSet I) :
    I.Nonempty :=
  sorry

end Ideal

end
