/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Countable
public import Mathlib.Logic.Equiv.List
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_4_3

/-!
# Remark 21.4.5 (book: Appendix A3): closure properties of countable sets

Source (Shoup, Appendix A3, keyed as Remark 21.4.5): for countable sets in the sense of
Definition 21.4.3,

(i) a finite union $S_1 ∪ ⋯ ∪ S_n$ and a finite product $S_1 × ⋯ × S_n$ of countable sets are
countable;
(ii) a countable union $⋃_{i=1}^∞ S_i$ of countable sets is countable;
(iii) if $S$ is countable, then the set of all finite sequences of elements of `S` is countable.

Mathlib owns all of these facts for `Set.Countable`; the clauses below are source-facing
statements of them, with the finite families indexed by `Fin n` and the set of finite sequences
represented by `List S`.
-/

@[expose] public section

open Set

/-- Remark 21.4.5 (1): if `S_1, …, S_n` are countable sets, then the finite union
`S_1 ∪ ⋯ ∪ S_n`, written `⋃ i, S i`, is countable. -/
theorem Set.countable_union_finset {α : Type u} {n : ℕ} {S : Fin n → Set α}
    (hS : ∀ i, (S i).Countable) : (⋃ i, S i).Countable :=
  sorry

/-- Remark 21.4.5 (2): if `S_1, …, S_n` are countable sets, then the finite product
`S_1 × ⋯ × S_n`, written `Set.pi Set.univ S`, is countable. -/
theorem Set.countable_prod_finset {α : Type u} {n : ℕ} {S : Fin n → Set α}
    (hS : ∀ i, (S i).Countable) : (Set.pi Set.univ S).Countable :=
  sorry

/-- Remark 21.4.5 (3): if `S_1, S_2, S_3, …` are countable sets, then the union
`⋃_{i=1}^∞ S_i`, written `⋃ i, S i`, is countable. -/
theorem Set.countable_union_seq {α : Type u} {S : ℕ → Set α}
    (hS : ∀ i, (S i).Countable) : (⋃ i, S i).Countable :=
  sorry

/-- Remark 21.4.5 (4): if `S` is a countable set, then the set of all finite sequences of
elements of `S`, i.e. the set `List S` of finite lists over `S` (including the empty sequence), is
countable. -/
theorem Set.countable_list {α : Type u} {S : Set α} (hS : S.Countable) :
    (Set.univ : Set (List S)).Countable :=
  sorry
