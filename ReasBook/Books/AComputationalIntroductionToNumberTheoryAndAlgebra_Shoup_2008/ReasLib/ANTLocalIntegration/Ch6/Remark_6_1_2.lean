/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Remark 6.1.2: negation of a finite sum

Part (iii) of Theorem 6.1.2, `-(a + b) = (-a) + (-b)`, generalizes to a finite sum with `k`
terms: `-(∑_{i = 1}^{k} aᵢ) = ∑_{i = 1}^{k} (-aᵢ)`, the empty sum (`k = 0`) being `0_G`.

Translation. The ambient abelian group is `AddCommGroup G`; the index range `1 ≤ i ≤ k` is the
finite index set `Finset.Icc 1 k` of a `ℕ`-indexed family `a`, which has exactly `k` terms and is
empty for `k = 0`. The canonical reusable owner of the identity for an arbitrary finite index set
is mathlib's `Finset.sum_neg_distrib`.
-/

@[expose] public section

universe u

namespace Ch6

/-- Remark 6.1.2: in an abelian group `G`, the inverse of a finite sum is the sum of the inverses
of its terms, `-(∑_{i = 1}^{k} aᵢ) = ∑_{i = 1}^{k} (-aᵢ)`, where the index range `1 ≤ i ≤ k` is
`Finset.Icc 1 k`. For `k = 0` the index set is empty, so the identity reads `-(0_G) = 0_G` by
`Finset.sum_empty`. This is the bridge form of mathlib's canonical
`Finset.sum_neg_distrib`. -/
theorem sum_Icc_one_neg_eq_neg_sum {G : Type u} [AddCommGroup G] (k : ℕ) (a : ℕ → G) :
    (∑ i ∈ Finset.Icc 1 k, -(a i)) = -(∑ i ∈ Finset.Icc 1 k, a i) :=
  sorry

end Ch6

end

-- Canonical owner underlying Remark 6.1.2: negation distributes over an arbitrary finite sum.
#check Finset.sum_neg_distrib
-- Empty-sum convention underlying Remark 6.1.2: the sum over the empty index set is `0_G`.
#check Finset.sum_empty
