/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Basic

@[expose] public section

open MvPolynomial Finset

universe u
namespace Ch7

/-- The two indices denote X and Y, irrespective of the degree bounds. -/
noncomputable def remark_7_4_5_monomial (R : Type u) [CommSemiring R]
    (i j : ℕ) (a : R) : MvPolynomial (Fin 2) R :=
  C a * X 0 ^ i * X 1 ^ j

noncomputable def remark_7_4_5_rectangularSum (R : Type u) [CommSemiring R]
    (k ℓ : ℕ) (a : ℕ → ℕ → R) : MvPolynomial (Fin 2) R :=
  ∑ i ∈ range (k + 1), ∑ j ∈ range (ℓ + 1), remark_7_4_5_monomial R i j (a i j)

theorem remark_7_4_5_sum_by_X (R : Type u) [CommSemiring R]
    (k ℓ : ℕ) (a : ℕ → ℕ → R) :
    remark_7_4_5_rectangularSum R k ℓ a =
      ∑ i ∈ range (k + 1),
        (∑ j ∈ range (ℓ + 1), C (a i j) * X (1 : Fin 2) ^ j) * X 0 ^ i := by
  sorry

theorem remark_7_4_5_sum_by_Y (R : Type u) [CommSemiring R]
    (k ℓ : ℕ) (a : ℕ → ℕ → R) :
    remark_7_4_5_rectangularSum R k ℓ a =
      ∑ j ∈ range (ℓ + 1),
        (∑ i ∈ range (k + 1), C (a i j) * X (0 : Fin 2) ^ i) * X 1 ^ j := by
  sorry

end Ch7
