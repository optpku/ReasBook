/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_6_Representation

/-!
# Representations of `δ` with respect to `γ` and `α` (Shoup §11.3, Exercise 11.6.7)

Source (Shoup, Exercise 11.12, tracked here under the label Exercise 11.6.7): let `p` be a prime,
`q` a prime dividing `p - 1`, `γ ∈ Z_p^*` an element generating a subgroup `G` of `Z_p^*` of order
`q`, and `α ∈ G`. For `δ ∈ G`, a *representation of `δ` with respect to `γ` and `α`* is a pair of
integers `(r, s)`, with `0 ≤ r < q` and `0 ≤ s < q`, such that `γ ^ r * α ^ s = δ`.

The data owner `DiscreteLog.Representation` (the pair `(r, s)`, its range conditions and defining
equation) and its companion API live in the sibling foundation module
`Ch11.Exercise_11_6_6_Representation`. This file states the definition in the source's concrete
setting `G = ⟨γ⟩ ⊆ (ZMod p)ˣ` with `p`, `q` prime, `q ∣ p - 1` and `orderOf γ = q`: every
representation carries out the source's conditions, and conversely every pair satisfying them
underlies a representation.

Statements only; every theorem-like body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Exercise 11.6.7: in the source's setting, `δ` has a representation with respect to `γ` and `α`
exactly when `δ ∈ G`, i.e. `δ ∈ Subgroup.zpowers γ`. Here `p` is prime, `q = orderOf γ > 0` with
`q ∣ p - 1`, so `⟨γ⟩` is the source's subgroup `G` of `(ZMod p)ˣ` of order `q`, and `α ∈ G`. A
representation is the bundled datum `x : Representation γ α δ q`, whose exponents `x.r`, `x.s` are
natural numbers (carrying `0 ≤ r`, `0 ≤ s`) satisfying `x.r < q`, `x.s < q` and
`γ ^ x.r * α ^ x.s = δ` (see `Representation.spec`). Note that the condition `hδ` is necessary:
`γ ^ r * α ^ s = δ` with `α ∈ ⟨γ⟩` forces `δ ∈ ⟨γ⟩`. -/
theorem exercise_11_6_7 (p q : ℕ) (hp : p.Prime) (hqpos : 0 < q) (hqdiv : q ∣ p - 1)
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ) (δ : (ZMod p)ˣ) :
    Nonempty (Representation γ α δ q) ↔ δ ∈ Subgroup.zpowers γ :=
  sorry

/-- Exercise 11.6.7, the defining conditions spelled out: over the source's setting, a
representation of `δ ∈ ⟨γ⟩` is precisely a pair `(r, s)` of natural numbers with `r < q`, `s < q`
and `γ ^ r * α ^ s = δ`, together with the converse construction building such a representation
from any such pair via `Representation.mkRepresentation`. -/
theorem exercise_11_6_7_iff (p q : ℕ) (hp : p.Prime) (hqpos : 0 < q) (hqdiv : q ∣ p - 1)
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ) (δ : (ZMod p)ˣ)
    (r s : ℕ) :
    (∃ x : Representation γ α δ q, x.r = r ∧ x.s = s) ↔
      r < q ∧ s < q ∧ γ ^ r * α ^ s = δ :=
  sorry

end DiscreteLog
