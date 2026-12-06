/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_5_2_BetaSequence

/-!
# Definition 11.5.2 (§11.2.5): the sequence β₁, β₂, …

Source (Shoup, §11.2.5, *A space-efficient square-root time algorithm*): after fixing a prime `p`,
a prime `q ∣ p − 1`, a generator `γ` of a subgroup `G = ⟨γ⟩ ≤ Z_p^*` of order `q`, an element
`α ∈ G`, and the step function `H : G → G` with `H(β) = β·α·γ^{F(β)}`, the text defines "β₁, β₂, …
as follows: β₁ := α and for i > 1, βᵢ := H(β_{i−1})".

Formalization map. The reusable primitive owner `DiscreteLog.betaSequence H α : ℕ → G`, the orbit
of `H` at `α` built from mathlib's iterate `H^[n] α`, lives in the sibling foundation module
`Ch11.Definition_11_5_2_BetaSequence`. This file holds the thin source-facing entry: the 1-indexed
`DiscreteLog.source_beta` view that recovers the source's `βᵢ` exactly, its base case and recursion
lemmas matching the source wording verbatim, and canonical-reuse anchors for `Function.iterate`.

Statements only; the labeled declaration's proof bodies are `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Definition 11.5.2 (§11.2.5): the sequence `β₁, β₂, …` of the space-efficient square-root time
algorithm, defined by the source as `β₁ := α` and, for `i > 1`, `βᵢ := H(β_{i−1})`. This is the
source-facing 1-indexed view of the reusable orbit owner `DiscreteLog.betaSequence`, sending the
source index `i` to `betaSequence H α (i - 1)` so that `source_beta H α 1 = α` and
`source_beta H α i = H (source_beta H α (i - 1))` for `i > 1`. -/
noncomputable def source_beta {G : Type u} (H : G → G) (α : G) (i : ℕ) : G :=
  betaSequence H α (i - 1)

/-- Source clause `β₁ := α` of Definition 11.5.2, stated literally in the source's 1-indexing. -/
theorem source_beta_one {G : Type u} (H : G → G) (α : G) :
    source_beta H α 1 = α :=
  sorry

/-- Source clause `βᵢ := H(β_{i−1})` for `i > 1` of Definition 11.5.2, stated literally in the
source's 1-indexing. -/
theorem source_beta_succ {G : Type u} (H : G → G) (α : G) (i : ℕ) (hi : 1 < i) :
    source_beta H α i = H (source_beta H α (i - 1)) :=
  sorry

/- Source object anchors for Definition 11.5.2: the reusable orbit owner and its companion
recursion API, plus the canonical mathlib iterate API it is built from. -/
#check @betaSequence
#check @betaSequence_eq_iterate
#check @betaSequence_zero
#check @betaSequence_succ
#check @Nat.iterate
#check @Function.iterate_zero_apply
#check @Function.iterate_succ_apply'

end DiscreteLog
