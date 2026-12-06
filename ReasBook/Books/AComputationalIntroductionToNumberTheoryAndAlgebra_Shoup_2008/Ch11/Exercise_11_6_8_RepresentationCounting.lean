/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_6_Representation
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Counting representations of `δ` with respect to `γ` and `α`

Reusable generic statements behind Shoup Exercise 11.6.8 (part (a) of Exercise 11.12): over a finite
commutative group, with `orderOf γ = q`, `α` generating the same cyclic subgroup as `γ`, and
`δ ∈ ⟨γ⟩`, there are precisely `q` representations of `δ` with respect to `γ` and `α`, and precisely
one of them has `s = 0`. The concrete `(ZMod p)ˣ` instance of the source lives in
`Ch11.Exercise_11_6_8`.

Statements only; every theorem-like body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

universe u

/-- The count `q` of representations of `δ` with respect to `γ` and `α`: over a finite commutative
group with `0 < q`, `orderOf γ = q`, `Subgroup.zpowers α = Subgroup.zpowers γ` and
`δ ∈ Subgroup.zpowers γ`, the full representation set has cardinality `q`. The generator condition
on `α` is load-bearing (for `α = 1` there is a unique representation, not `q`). -/
theorem representationCount {G : Type u} [CommGroup G] [Finite G] {q : ℕ} (hq : 0 < q)
    {γ α δ : G} (hγ : orderOf γ = q) (hαgen : Subgroup.zpowers α = Subgroup.zpowers γ)
    (hδ : δ ∈ Subgroup.zpowers γ) :
    {x : Representation γ α δ q | True}.ncard = q :=
  sorry

/-- Exactly one representation of `δ` with respect to `γ` and `α` has `s = 0`: over a commutative
group with `orderOf γ = q`, `Subgroup.zpowers α = Subgroup.zpowers γ` and
`δ ∈ Subgroup.zpowers γ`, the `s = 0` slice is a singleton. This is the generic form of the
uniqueness clause of Exercise 11.6.8 (2). -/
theorem representationExistsUniqueSZero {G : Type u} [CommGroup G] {q : ℕ} {γ α δ : G}
    (hγ : orderOf γ = q) (hαgen : Subgroup.zpowers α = Subgroup.zpowers γ)
    (hδ : δ ∈ Subgroup.zpowers γ) :
    ∃! x : Representation γ α δ q, x.s = 0 :=
  sorry

/-- The `s = 0` slice of the representations has exactly one element (the cardinality-one view of
`representationExistsUniqueSZero`). -/
theorem representationSZero_count {G : Type u} [CommGroup G] {q : ℕ} {γ α δ : G}
    (hγ : orderOf γ = q) (hαgen : Subgroup.zpowers α = Subgroup.zpowers γ)
    (hδ : δ ∈ Subgroup.zpowers γ) :
    {x : Representation γ α δ q | x.s = 0}.ncard = 1 :=
  sorry

end DiscreteLog
