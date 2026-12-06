/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.LinearRecurrence

/-!
# Linearly generated sequences

For a field `F`, an `F`-vector space `V`, and a sequence `Ψ : ℕ → V`, the sequence is *linearly
generated* (over `F`) when there are an order `k : ℕ` and coefficients `c : Fin k → F` with

`Ψ (k + i) = ∑ j : Fin k, c j • Ψ (j + i)`  for all `i : ℕ`.

The order and the coefficients are existentially quantified: the predicate records that a
recurrence exists, not a chosen one. The scaling field `F` is an explicit argument
because it cannot be recovered from the sequence `Ψ : ℕ → V` alone. Such a sequence is determined
by its initial segment together with the coefficients of its recurrence; this is the companion
result `eq_of_eq_init`.

Mathlib's bundled `LinearRecurrence` describes scalar recurrences on `R`-valued sequences with a
fixed order, so it does not cover the existential order over an arbitrary `V` used here.
-/

public section

universe u v

namespace LinearlyGenerated

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- A sequence `Ψ : ℕ → V` over an `F`-vector space `V` is linearly generated over `F` if there
exist an order `k` and scalars `c : Fin k → F` such that `Ψ (k + i) = ∑ j : Fin k, c j • Ψ (j + i)`
for every `i : ℕ`. -/
def IsLinearlyGenerated (F : Type u) [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    (Ψ : ℕ → V) : Prop :=
  ∃ k : ℕ, ∃ c : Fin k → F, ∀ i : ℕ, Ψ (k + i) = ∑ j : Fin k, c j • Ψ (j + i)

/-- The predicate `IsLinearlyGenerated` unfolds to the existence of an order `k` and coefficients
`c : Fin k → F` realizing the recurrence `Ψ (k + i) = ∑ j : Fin k, c j • Ψ (j + i)`. -/
theorem isLinearlyGenerated_def (Ψ : ℕ → V) :
    IsLinearlyGenerated F Ψ ↔
      ∃ k : ℕ, ∃ c : Fin k → F, ∀ i : ℕ, Ψ (k + i) = ∑ j : Fin k, c j • Ψ (j + i) :=
  sorry

/-- A sequence satisfying a linear recurrence of order `k` with coefficients `c` is determined by
its first `k` terms: if two sequences `Ψ` and `Ψ'` both satisfy
`u (k + i) = ∑ j : Fin k, c j • u (j + i)` for all `i : ℕ` and agree on every `j : Fin k`, then
`Ψ' = Ψ`. -/
theorem eq_of_eq_init {k : ℕ} {c : Fin k → F} {Ψ Ψ' : ℕ → V}
    (hΨ : ∀ i : ℕ, Ψ (k + i) = ∑ j : Fin k, c j • Ψ (j + i))
    (hΨ' : ∀ i : ℕ, Ψ' (k + i) = ∑ j : Fin k, c j • Ψ' (j + i))
    (hinit : ∀ j : Fin k, Ψ' j = Ψ j) :
    Ψ' = Ψ :=
  sorry

end LinearlyGenerated

end
