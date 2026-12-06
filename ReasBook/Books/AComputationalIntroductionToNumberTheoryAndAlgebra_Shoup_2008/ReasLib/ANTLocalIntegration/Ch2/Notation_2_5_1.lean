/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Notation 2.5.1: finite sums of residue classes modulo `n`

For residue classes `α₁, …, α_k ∈ Z_n` the source writes their sum as `∑_{i = 1}^{k} αᵢ`, with the
convention that this sum is `[0]` when `k = 0`. It then records that
`-∑_{i = 1}^{k} αᵢ = ∑_{i = 1}^{k} (-αᵢ)`; that is, the additive inverse of the sum is the sum of
the additive inverses.

Translations used below: the residue ring `Z_n` of Section 2.5 is `ZMod n`, the finite index range
`1 ≤ i ≤ k` is a finite index family together with the big-operator notation `∑ i, f i` (so the
empty-sum convention `k = 0` is the `Finset.univ` case for `IsEmpty (Fin 0)`), and the source's
`[0]` is the additive identity `0 : ZMod n`. The source's own `∑_{i = 1}^{k}` notation is
deliberately not introduced: the canonical `∑` operator already owns it. The ambient "`n` is a
positive integer" is a precondition of the residue-class construction rather than a hypothesis of
these identities, so no positivity side condition is carried here.

The underlying canonical owners are `Finset.sum` for the iterated sum, `Finset.sum_neg_distrib` for
the negation law, and `Finset.sum_empty`/`Finset.sum_range_zero` for the empty-sum convention. Since
the canonical laws are polymorphic and do not name the residue-ring / iterated-range presentation
of the source, those readings are recorded here as thin source-faithful bridge declarations.
-/

public section

namespace ZMod

/-- Notation 2.5.1 (1): the empty sum of residue classes equals `[0]`, i.e. the additive identity
`0 : ZMod n`; the convention fixing `∑_{i = 1}^{k} αᵢ` for `k = 0`. -/
theorem sum_of_residueClasses_zero {n : ℕ} (α : Fin 0 → ZMod n) : (∑ i, α i) = 0 :=
  sorry

/-- Notation 2.5.1 (2): the additive inverse of a finite sum of residue classes is the sum of the
additive inverses, `-∑_{i = 1}^{k} αᵢ = ∑_{i = 1}^{k} (-αᵢ)`, stated over a general finite index
family. -/
theorem sum_neg_eq_neg_sum {n : ℕ} {ι : Type u} (s : Finset ι) (α : ι → ZMod n) :
    (∑ i ∈ s, -(α i)) = -(∑ i ∈ s, α i) :=
  sorry

/-- Notation 2.5.1 (2): the additive inverse of a finite sum of residue classes is the sum of the
additive inverses, `-∑_{i = 1}^{k} αᵢ = ∑_{i = 1}^{k} (-αᵢ)`, in the source's literal iterated-range
presentation `i = 1, …, k`. -/
theorem sum_neg_eq_neg_sum_of_residueClasses_range {n : ℕ} (k : ℕ) (α : ℕ → ZMod n) :
    (∑ i ∈ Finset.range k, -(α i)) = -(∑ i ∈ Finset.range k, α i) :=
  sorry

end ZMod

-- Canonical mathlib owners underlying Notation 2.5.1: the iterated-sum big operator `∑`, the
-- negation law for finite sums, and the empty-sum / iterated-range conventions.
#check Finset.sum
#check Finset.sum_neg_distrib
#check Finset.sum_empty
#check Finset.sum_range_zero
#check Finset.sum_range_succ
