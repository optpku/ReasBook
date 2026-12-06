/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_3_2
public import Mathlib.GroupTheory.Coset.Defs
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch6.Notation_6_3_2

/-!
# Theorem 6.3.1: the relation `a ≡ b (mod H)` is an equivalence relation

Shoup, Theorem 6.13 (labelled Theorem 6.3.1 here), section 6.3: if `G` is an abelian group and
`H` is a subgroup of `G`, then for all `a, b, c : G` the congruence `a ≡ b (mod H)`, meaning
`a - b ∈ H`, is reflexive, symmetric and transitive.

Translation. The source congruence is the project predicate `Ch6.AddCongruentMod`. The three
lettered clauses are stated as atomic theorems, and the closing assertion that the congruence is
an equivalence relation is exposed as the canonical mathlib `Equivalence` structure
`Ch6.addCongruentMod_equivalence`.
-/

@[expose] public section

open Ch6

universe u

namespace Ch6

/-- Theorem 6.3.1: for an abelian group `G` and a subgroup `H ≤ G`, the congruence
`a ≡ b (mod H)`, i.e. `a - b ∈ H`, is an equivalence relation on `G`. -/
theorem addCongruentMod_equivalence {G : Type u} [AddCommGroup G] (H : AddSubgroup G) :
    Equivalence (AddCongruentMod H) :=
  by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      change a - a ∈ H
      rw [sub_self]
      exact H.zero_mem
    · intro a b h
      change a - b ∈ H at h
      change b - a ∈ H
      rw [← neg_sub]
      exact H.neg_mem h
    · intro a b c hab hbc
      change a - b ∈ H at hab
      change b - c ∈ H at hbc
      change a - c ∈ H
      rw [← sub_add_sub_cancel a b c]
      exact H.add_mem hab hbc

/-- Theorem 6.3.1 (1): for an abelian group `G`, a subgroup `H ≤ G` and `a : G`,
`a ≡ a (mod H)`, i.e. `a - a = 0` lies in `H`. -/
theorem addCongruentMod_refl {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (a : G) :
    AddCongruentMod H a a :=
  by
    change a - a ∈ H
    simpa only [sub_self] using H.zero_mem

/-- Theorem 6.3.1 (2): if `a ≡ b (mod H)`, then `b ≡ a (mod H)`; indeed `H` contains
`-(a - b) = b - a`. -/
theorem addCongruentMod_symm {G : Type u} [AddCommGroup G] (H : AddSubgroup G) {a b : G}
    (h : AddCongruentMod H a b) : AddCongruentMod H b a :=
  by
    change b - a ∈ H
    change a - b ∈ H at h
    simpa only [neg_sub] using H.neg_mem h

/-- Theorem 6.3.1 (3): if `a ≡ b (mod H)` and `b ≡ c (mod H)`, then `a ≡ c (mod H)`; indeed `H`
contains `(a - b) + (b - c) = a - c`. -/
theorem addCongruentMod_trans {G : Type u} [AddCommGroup G] (H : AddSubgroup G) {a b c : G}
    (hab : AddCongruentMod H a b) (hbc : AddCongruentMod H b c) : AddCongruentMod H a c :=
  by
    change a - b ∈ H at hab
    change b - c ∈ H at hbc
    change a - c ∈ H
    simpa only [sub_add_sub_cancel] using H.add_mem hab hbc

/-- Bridge between the source sign convention `a - b ∈ H` and mathlib's additive coset relation
`QuotientAddGroup.rightRel H`, whose defining membership is `b + -a ∈ H`. -/
theorem addCongruentMod_iff_var {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (a b : G) :
    AddCongruentMod H a b ↔ QuotientAddGroup.rightRel H a b :=
  by
    rw [QuotientAddGroup.rightRel_apply]
    change a - b ∈ H ↔ b + -a ∈ H
    rw [← sub_eq_add_neg, ← neg_sub a b, neg_mem_iff]

end Ch6

end
