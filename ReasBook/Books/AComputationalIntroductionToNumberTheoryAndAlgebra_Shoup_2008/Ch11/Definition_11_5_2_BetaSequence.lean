/-
Authors: Yankun Wang
-/

module

public import Mathlib.Logic.Function.Iterate

/-!
# The sequence β₁, β₂, … of §11.2.5 (foundation for Definition 11.5.2)

Source (Shoup, §11.2.5, *A space-efficient square-root time algorithm*): to analyze the algorithm,
the text defines "β₁, β₂, … as follows: β₁ := α and for i > 1, βᵢ := H(β_{i−1})", where
`H : G → G` is the algorithm's step function `β ↦ β·α·γ^{F(β)}` on the order-`q` subgroup
`G = ⟨γ⟩ ≤ Z_p^*` and `α ∈ G` is the input.

The source's datum is the orbit of `H` starting at `α`, i.e. mathlib's iterate `H^[n] α`. This
module owns the reusable primitive `DiscreteLog.betaSequence`, a `ℕ`-indexed function
`betaSequence H α : ℕ → G`, together with its base case, successor recursion, and normal-form
bridge to the canonical `Function.iterate` API. It is deliberately polymorphic in the carrier,
since the source's recursion refers to `H` and `α` only; the concrete subgroup carrier
`↥(Subgroup.zpowers γ)` and the concrete `H` are supplied at each §11.2.5 use site (the source's
`β = βᵢ = γ^x α^i` loop invariants of Exercise 11.5 are separate assertions and are not folded in).

The sequence is concrete non-Prop data; the only deferred obligations are the two `Prop`-valued
recurrence laws, which are recorded with `:= sorry` in this statement stage.
-/

@[expose] public section

namespace DiscreteLog

/-- Definition 11.5.2 (§11.2.5): the sequence `β₁, β₂, …` defined by the source as `β₁ := α` and
`βᵢ := H(β_{i−1})` for `i > 1`. This is the orbit of the endofunction `H` starting at `α`,
implemented (0-indexed) as mathlib's iterate `n ↦ H^[n] α`; the source's 1-indexed `βᵢ` is
recovered by `DiscreteLog.source_beta`. -/
noncomputable def betaSequence {G : Type u} (H : G → G) (α : G) : ℕ → G :=
  fun n ↦ H^[n] α

/-- Normal-form bridge for `betaSequence`: the sequence is the orbit of `H` at `α`, matching
mathlib's iterate `H^[n] α` pointwise. -/
theorem betaSequence_eq_iterate {G : Type u} (H : G → G) (α : G) (n : ℕ) :
    betaSequence H α n = H^[n] α :=
  sorry

/-- Base case of Definition 11.5.2: the source clause `β₁ := α`, stated at index `0` of the
0-indexed owner (the source's `β₁`). -/
theorem betaSequence_zero {G : Type u} (H : G → G) (α : G) :
    betaSequence H α 0 = α :=
  sorry

/-- Recursion of Definition 11.5.2: the source clause `βᵢ := H(β_{i−1})` for `i > 1`, stated in
successor form on the 0-indexed owner. -/
theorem betaSequence_succ {G : Type u} (H : G → G) (α : G) (n : ℕ) :
    betaSequence H α (n + 1) = H (betaSequence H α n) :=
  sorry

end DiscreteLog
