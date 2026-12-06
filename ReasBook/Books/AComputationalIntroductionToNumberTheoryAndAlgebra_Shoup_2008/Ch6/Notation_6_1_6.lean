/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Notation 6.1.6: finite sums in an abelian group

For elements `a₁, …, a_k` of an abelian group `G` the source writes their sum as
`∑_{i = 1}^{k} aᵢ`, the iterated sum `a₁ + ⋯ + a_k`, and fixes the convention that this sum is
`0_G` when `k = 0`. It also states that part (iii) of Theorem 6.3 generalizes, so that
`−(∑_{i = 1}^{k} aᵢ) = ∑_{i = 1}^{k} (−aᵢ)`.

Translation: Chapter 6 identifies an abelian group with `AddCommGroup G`, and the finite index
range `1 ≤ i ≤ k` is a finite index family with the big-operator notation `∑ i, a i`, i.e. the
canonical `Finset.sum` over `Finset.univ : Finset (Fin k)` (0-based), or `∑ i ∈ Finset.range k`
for a `ℕ`-indexed family. The empty-sum convention `k = 0` is `Finset.sum_empty` /
`Finset.sum_range_zero`. The source's own `∑_{i = 1}^{k}` notation is deliberately not
introduced: the canonical `∑` operator already owns it, so this item is recorded as a labeled
`#check` block rather than a new declaration.
-/

-- Notation 6.1.6: the iterated sum `a₁ + ⋯ + a_k` is `Finset.sum`, whose empty case (`k = 0`) is
-- `0_G`; `sum_range_succ` records the recursive step adding `a_k`.
#check Finset.sum
#check Finset.sum_empty
#check Finset.sum_range_zero
#check Finset.sum_range_succ

-- Notation 6.1.6: the generalization of Theorem 6.3 (iii) to finite sums, `−(∑ aᵢ) = ∑ (−aᵢ)`.
#check Finset.sum_neg_distrib
