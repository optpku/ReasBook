/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Operations
public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# The σ-power-action locus `D(k)` of the AKS analysis (Remark 21.3.7 context)

Shoup, Section 21.2 ("The algorithm and its analysis"), defines, for a ring element `α` and an
integer `k`, the power-action set

  `D(k) := {α ∈ E : σ_k(α) = α^k}`,

"the set of all `α` for which `σ_k` acts like the `k`-power map on `α`". Here `E` is the quotient
ring `Z_p[X] / (X^r - 1)` and `σ_k` is the `Z_p`-algebra endomorphism of `E` sending `ξ = [X]` to
`ξ^k`.

Only the ring multiplication, the power `α^k`, and the endomorphism `σ : E →+* E` enter this
definition, so the owner below is stated for an arbitrary commutative ring `E` and an arbitrary
ring endomorphism `σ`. This set is the primitive object reused throughout the σ/`C`/`D`
development and by the cardinality bounds `Lemma 21.9` / `Lemma 21.10` on `S = τ(D(n))`.

Mathlib has `Function.fixedPoints`, the untwisted fixed-point set of a self-map, but no owner for
the `k`-power-twisted locus `{α | σ α = α ^ k}`, so this is not a canonical reuse.
-/

public section

universe u

variable {E : Type u} [CommRing E]

/-- The power-action locus `D(k) = {α : E | σ α = α ^ k}`: the set of all elements on which the
ring endomorphism `σ` acts like the `k`-power map. This is the owner behind the set `D(k)` used in
Shoup's AKS analysis (Remark 21.3.7 and its context). -/
def PowAction.locus (σ : E →+* E) (k : ℕ) : Set E :=
  {α | σ α = α ^ k}

namespace PowAction

/-- Unfolding specification of `PowAction.locus`: `locus σ k` is the set comprehension
`{α | σ α = α ^ k}`. -/
theorem locus_def (σ : E →+* E) (k : ℕ) : locus σ k = {α | σ α = α ^ k} := sorry

/-- Membership companion for `PowAction.locus`, exposing the source's defining condition: `α`
lies in `locus σ k` exactly when `σ α = α ^ k`, i.e. `σ` acts like the `k`-power map on `α`. -/
theorem mem_locus (σ : E →+* E) (k : ℕ) (α : E) : α ∈ locus σ k ↔ σ α = α ^ k := sorry

end PowAction

end
