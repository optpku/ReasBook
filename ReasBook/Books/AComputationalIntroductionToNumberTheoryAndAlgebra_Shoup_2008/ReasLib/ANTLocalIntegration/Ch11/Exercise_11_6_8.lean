/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_8_RepresentationCounting
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_6_Representation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

/-!
# Counting representations of `δ` with respect to `γ` and `α` (Shoup §11.3, Exercise 11.6.8)

Source (Shoup, Exercise 11.6.8, part (a) of Exercise 11.12): under the notation of Exercise 11.12,
let `p` be a prime, `q` a prime dividing `p - 1`, `γ ∈ Z_p^*` an element generating a subgroup `G`
of `Z_p^*` of order `q`, and `α ∈ G`. For `δ ∈ G`, a *representation of `δ` with respect to `γ` and
`α`* is a pair `(r, s)` with `0 ≤ r < q`, `0 ≤ s < q` and `γ ^ r * α ^ s = δ`. Then for every
`δ ∈ G` there are precisely `q` such representations, and among these precisely one has `s = 0`.

The data owner `DiscreteLog.Representation` lives in `Ch11.Exercise_11_6_6_Representation`; the
generic counting statements `DiscreteLog.representationCount`,
`DiscreteLog.representationExistsUniqueSZero` and `DiscreteLog.representationSZero_count` live in
the sibling foundation module `Ch11.Exercise_11_6_8_RepresentationCounting`. This file states the
two labelled clauses in the source's concrete setting `G = ⟨γ⟩ ⊆ (ZMod p)ˣ`.

The count `q` is load-bearing on `α` generating the same subgroup: membership in `⟨γ⟩` alone only
gives `orderOf α ∣ q`, and for `α = 1` the pair `(r, 0)` with `γ ^ r = δ` is the only
representation, so the count would be `1 ≠ q`. The hypothesis `orderOf α = q` (`hαorder`) is
therefore kept explicitly, as in Exercise 11.6.6 (a). The uniqueness clause `∃! x, x.s = 0` is
correct as stated without it.

Statements only; every theorem-like body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Exercise 11.6.8 (1): for every `δ ∈ G`, there are precisely `q` representations `(r, s)` of `δ`
with respect to `γ` and `α`. In the source's setting `G = ⟨γ⟩ ⊆ (ZMod p)ˣ` with `p`, `q` prime,
`q ∣ p - 1` and `orderOf γ = q`, the count `q` is the order of `⟨γ⟩`; `hα, hδ` are the source's
`α, δ ∈ G`. The count needs `α` to generate the same subgroup, i.e. `orderOf α = q` (`hαorder`):
without it (e.g. `α = 1`) there is a unique representation, not `q`. -/
theorem exercise_11_6_8_part_a_count (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ α δ : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ)
    (hδ : δ ∈ Subgroup.zpowers γ) :
    {x : Representation γ α δ q | True}.ncard = q :=
  sorry

/-- Exercise 11.6.8 (2): among the representations of `δ` with respect to `γ` and `α`, there is
precisely one with `s = 0`. This is the source's canonical representative, exhibiting `δ = γ ^ r`
as a pure power of `γ`; no order hypothesis on `α` is needed. It is the source-facing instance of
the generic owner `DiscreteLog.representationExistsUniqueSZero`. -/
theorem exercise_11_6_8_part_a_s_eq_zero (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqdiv : q ∣ p - 1) (γ α δ : (ZMod p)ˣ) (hγ : orderOf γ = q)
    (hα : α ∈ Subgroup.zpowers γ) (hδ : δ ∈ Subgroup.zpowers γ) :
    ∃! x : Representation γ α δ q, x.s = 0 :=
  sorry

end DiscreteLog
