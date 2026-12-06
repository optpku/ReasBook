/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.NatAbs

/-!
# Polynomial time on a cost function

The source's §3.2 definition of a *polynomial-time* algorithm: the running time on inputs of size
`n` is at most `a n^b + c` for some constants `a`, `b`, and `c`, written `n^O(1)` by a theoretical
computer scientist. This module owns the reusable growth class
`Ch3.IsPolynomialTime (f : ℕ → ℕ)` on a cost function from input size to running time,
plus its unfolding and pointwise-domination API. It has no dependency on the source-facing item.
-/

namespace Ch3

public section

/-- `IsPolynomialTime f` holds when the cost function `f : ℕ → ℕ` is pointwise bounded by the
source's polynomial family `n ↦ a * n ^ b + c`, i.e. `f n ≤ a * n ^ b + c` for every input size
`n` and some constants `a`, `b`, and `c`. -/
def IsPolynomialTime (f : ℕ → ℕ) : Prop :=
  ∃ a b c : ℕ, ∀ n : ℕ, f n ≤ a * n ^ b + c

/-- Unfolding lemma for `IsPolynomialTime`: the `_iff` normal form
`∃ a b c, ∀ n, f n ≤ a * n ^ b + c` of the polynomial-time predicate. -/
theorem isPolynomialTime_iff {f : ℕ → ℕ} :
    IsPolynomialTime f ↔ ∃ a b c : ℕ, ∀ n : ℕ, f n ≤ a * n ^ b + c :=
  sorry

/-- Definitional form of the polynomial-time predicate, recording that `IsPolynomialTime f` *is*
the constant polynomial bound `∃ a b c, ∀ n, f n ≤ a * n ^ b + c`. -/
theorem isPolynomialTime_def (f : ℕ → ℕ) :
    IsPolynomialTime f = (∃ a b c : ℕ, ∀ n : ℕ, f n ≤ a * n ^ b + c) :=
  sorry

/-- The source's `n^O(1)` reading: `f` is polynomial time exactly when it is pointwise dominated by
a member `g` of the source's polynomial family `{n ↦ a * n ^ b + c}`. Domination is stated on the
magnitudes `natAbs`, so `f` is compared as the `ℤ`-valued `fun n ↦ (f n : ℤ)` through
`Int.natAbs`, never presupposing nonnegativity. -/
theorem isPolynomialTime_iff_exists_dominated {f : ℕ → ℕ} :
    IsPolynomialTime f ↔
      ∃ g : ℕ → ℕ, (∃ a b c : ℕ, ∀ n : ℕ, g n = a * n ^ b + c) ∧
        ∀ n : ℕ, ((f n : ℤ)).natAbs ≤ ((g n : ℤ)).natAbs :=
  sorry

end

end Ch3
