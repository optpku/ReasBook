/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_1_2_EquivalenceClass

/-!
# Theorem 2.1.1: elementary properties of equivalence classes

Theorem 2.1 (Shoup, §2.1). Let `∼` be an equivalence relation on a set `S`, and for `a ∈ S` let
`[a]` denote its equivalence class. Then for all `a b ∈ S`:

* (i) `a ∈ [a]`;
* (ii) `a ∈ [b]` implies `[a] = [b]`.

The carrier `S` is the type `α`, the equivalence relation `∼` is the explicit parameter
`r : Setoid α`, and the class `[a]` is the existing owner `Ch2.equivalenceClassOf r a = {x | r x a}`
of Definition 2.1.2. Both clauses are stated literally at the set level with the membership
dictionary `Ch2.mem_equivalenceClassOf`; the underlying canonical facts are reflexivity of `r` and
`Quotient.sound`.
-/

public section

namespace Ch2.Theorem_2_1_1

universe u

variable {α : Type u}

/-- Theorem 2.1.1 (1): for an equivalence relation `r` on `α` and `a : α`, the element `a` lies in
its own equivalence class `[a] = Ch2.equivalenceClassOf r a = {x | r x a}`, because `r` is
reflexive. -/
theorem mem_self (r : Setoid α) (a : α) : a ∈ equivalenceClassOf r a :=
  by
    change r.r a a
    exact r.iseqv.refl a

/-- Theorem 2.1.1 (2): if `a ∈ [b]`, that is `a` is equivalent to `b`, then the classes agree:
`[a] = [b]` as sets. This is the set-level form of `Quotient.sound`. -/
theorem eq_of_mem (r : Setoid α) (a b : α) (h : a ∈ equivalenceClassOf r b) :
    equivalenceClassOf r a = equivalenceClassOf r b :=
  by
    ext x
    change r x a ↔ r x b
    change r a b at h
    exact ⟨fun hx => r.trans hx h, fun hx => r.trans hx (r.symm h)⟩

end Ch2.Theorem_2_1_1
