/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_4_3
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Companion API for Assumption 4.4.1: the entry bound and the standing assumption

The source (Shoup, §4.4) makes three standing hypotheses on the `m × m` integer matrices
`A`, `B` with product `C := AB`:

* `M` is the maximum absolute value of the entries of `A` and `B`, read here as the statement
  that every entry satisfies `|A r s| ≤ M` and `|B s t| ≤ M`;
* consequently the entries of `C := AB` satisfy `|c_{rt}| ≤ M' := M ^ 2 * m`, the bound owned by
  `Matrix.Bound` in `Ch4.Assumption_4_4_1_Bound`;
* the standing simplifying assumption `m ≤ M`.

This module records those companions: the bound on the product entries is stated for the actual
matrix product `A * B` (so it reuses the entry rule (4.1) of `Ch4.Exercise_4_4_1` through the
canonical `Matrix.mul_apply`). Statements
only; proof bodies are `:= sorry`.
-/

public section

namespace Matrix

/-- Assumption 4.4.1 [reading of "`M` is the maximum absolute value of the entries"]: the
hypothesis `h : ∀ r s, |A r s| ≤ M` supplies the entrywise bound `|A r s| ≤ M` for any chosen row
and column. Thin projection-style companion making the source's "maximum absolute value of the
entries" wording directly usable as a hypothesis. -/
theorem abs_entry_le_of_bound {m : ℕ} {M : ℤ} {A : Matrix (Fin m) (Fin m) ℤ}
    (h : ∀ r s, |A r s| ≤ M) (r s : Fin m) : |A r s| ≤ M :=
  sorry

/-- Assumption 4.4.1 [entries of `C := AB` are bounded by `M' := M ^ 2 * m`]: if the entries of
`A` and `B` are bounded in absolute value by `M`, then for all `r, t : Fin m` the entry
`(A * B) r t` of the product matrix `C := AB` satisfies `|(A * B) r t| ≤ M ^ 2 * m`, i.e.
`|c_{rt}| ≤ M ^ 2 * m`, the source's `M'`. Uses the source's entry rule (4.1). -/
theorem abs_entry_mul_le_bound {m : ℕ} {M : ℤ} {A B : Matrix (Fin m) (Fin m) ℤ}
    (hA : ∀ r s, |A r s| ≤ M) (hB : ∀ s t, |B s t| ≤ M) (r t : Fin m) :
    |(A * B) r t| ≤ M ^ 2 * (m : ℤ) :=
  sorry

end Matrix

end
