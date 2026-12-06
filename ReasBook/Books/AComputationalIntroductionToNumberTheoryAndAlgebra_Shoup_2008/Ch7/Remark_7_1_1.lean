/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Remark 7.1.1: distributivity for two finite sums

In a commutative ring `R` and for all `a₁, …, a_k, b₁, …, b_ℓ ∈ R`, the distributive law implies
`(a₁ + ⋯ + a_k) (b₁ + ⋯ + b_ℓ) = ∑_{1 ≤ i ≤ k, 1 ≤ j ≤ ℓ} a_i b_j`.
-/

universe u

public section

open Finset

/-
Remark 7.1.1: in a commutative ring `R`, for families `a : Fin k → R` and `b : Fin ℓ → R`
the distributive law gives `(∑ i, a i) * (∑ j, b j) = ∑ i, ∑ j, a i * b j`. -/
#check (Fintype.sum_mul_sum : ∀ {R : Type u} [CommRing R] {k ℓ : ℕ} (a : Fin k → R) (b : Fin ℓ → R),
  (∑ i, a i) * (∑ j, b j) = ∑ i, ∑ j, a i * b j)
