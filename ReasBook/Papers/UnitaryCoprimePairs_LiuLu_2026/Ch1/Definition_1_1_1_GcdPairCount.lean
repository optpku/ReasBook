/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

open Finset

/-!
# Ordered-index gcd pair counts

The deterministic statistic behind Definition 1.1.1: the number of ordered pairs of distinct
indices `1 ≤ i ≠ j ≤ m` whose values have greatest common divisor equal to a fixed `l`.
-/

/-- The ordered pairs `(i, j)` of distinct indices of `Fin m`, i.e. `1 ≤ i ≠ j ≤ m`. -/
def distinctIndexPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2

/-- Membership in `distinctIndexPairs m` is inequivalence of the two coordinates. -/
theorem mem_distinctIndexPairs {m : ℕ} {p : Fin m × Fin m} :
    p ∈ distinctIndexPairs m ↔ p.1 ≠ p.2 := by
  simp [distinctIndexPairs]

/-- The number of ordered pairs `(i, j)` of distinct indices of `Fin m` is `m (m - 1)`. -/
theorem card_distinctIndexPairs (m : ℕ) :
    (distinctIndexPairs m).card = m * (m - 1) := by
  classical
  have he : distinctIndexPairs m = (Finset.univ : Finset (Fin m)).offDiag := by
    ext p
    simp [distinctIndexPairs, Finset.mem_offDiag]
  rw [he, Finset.offDiag_card]
  simp only [Finset.card_univ, Fintype.card_fin]
  simpa using (Nat.mul_sub_left_distrib m m 1).symm

/-- The value at `x` of `Y^{(l)}_{m,n}`, the indicator sum
`∑_{1 ≤ i ≠ j ≤ m} 1_{gcd (x i, x j) = l}`. -/
def gcdPairCount {m : ℕ} (l : ℕ) (x : Fin m → ℕ) : ℕ :=
  ((distinctIndexPairs m).filter fun p ↦ Nat.gcd (x p.1) (x p.2) = l).card

/-- `gcdPairCount l x` is the indicator sum of the events `gcd (x i, x j) = l` over the
ordered index pairs `1 ≤ i ≠ j ≤ m`. -/
theorem gcdPairCount_apply {m : ℕ} (l : ℕ) (x : Fin m → ℕ) :
    gcdPairCount l x =
      ∑ p ∈ distinctIndexPairs m, if Nat.gcd (x p.1) (x p.2) = l then 1 else 0 := by
  classical
  simp [gcdPairCount, Finset.card_filter]

/-- The number of ordered pairs `i ≠ j` with `gcd (x i, x j) = 1`, the specialization `l = 1`. -/
def coprimePairCount {m : ℕ} (x : Fin m → ℕ) : ℕ := gcdPairCount 1 x

/-- `coprimePairCount` is `gcdPairCount 1`. -/
theorem coprimePairCount_apply {m : ℕ} (x : Fin m → ℕ) :
    coprimePairCount x = gcdPairCount 1 x := rfl

end
