/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_5

/-!
# Summations of Möbius-weighted multiplicative functions over divisors

Source: Shoup, §2.9 "Summations over divisors", Theorem 2.38 (pipeline item
Theorem 2.11.2).

For a multiplicative arithmetic function `f` and a nonzero natural number
`n = p₁ ^ e₁ ⋯ p_r ^ e_r`, the Möbius-weighted divisor sum `∑ d ∣ n, μ d * f d`
equals the product `∏ p ∈ n.primeFactors, (1 - f p)`.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-! Canonical mathlib identity (book Theorem 2.38, squarefree case), in the opposite
orientation: for squarefree `n`, `∏ p ∈ n.primeFactors, (1 - f p)` equals the
Möbius-weighted divisor sum `∑ d ∈ n.divisors, μ d * f d`. -/
#check @ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree

namespace ArithmeticFunction.IsMultiplicative

/-- Theorem 2.11.2 (book Theorem 2.38). Let `f` be a multiplicative arithmetic function.
If `n ≠ 0` has prime factorization `n = p₁ ^ e₁ ⋯ p_r ^ e_r`, then
`∑ d ∣ n, μ d * f d = (1 - f p₁) ⋯ (1 - f p_r)`; the distinct primes are represented by
the canonical set `n.primeFactors`, giving `∏ p ∈ n.primeFactors, (1 - f p)`. -/
theorem mobius_mul_sum_divisors_eq_prod_primeFactors {R : Type u} [CommRing R]
    (f : ArithmeticFunction R) (hf : f.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, μ d * f d = ∏ p ∈ n.primeFactors, (1 - f p) := by
      let r := ∏ p ∈ n.primeFactors, p
      have hr : Squarefree r := by
        apply Finset.squarefree_prod_of_pairwise_isCoprime
        · intro p hp q hq hne
          change IsRelPrime p q
          rw [← Nat.coprime_iff_isRelPrime]
          exact (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr hne
        · exact fun p hp ↦ (Nat.mem_primeFactors.mp hp).1.squarefree
      have hrd : r ∣ n := Nat.prod_primeFactors_dvd n
      calc
        _ = ∑ d ∈ r.divisors, μ d * f d := by
          symm
          apply Finset.sum_subset
          · intro d hd
            exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hrd, hn⟩
          · intro d hd hnot
            have hnotsq : ¬Squarefree d := by
              intro hsq
              apply hnot
              refine Nat.mem_divisors.mpr ⟨?_, hr.ne_zero⟩
              rw [← Nat.prod_primeFactors_of_squarefree hsq]
              exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn)
            simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnotsq]
        _ = _ := by
          rw [← hf.prodPrimeFactors_one_sub_of_squarefree f hr, Nat.primeFactors_prod_primeFactors]

/-- The canonical squarefree special case, in the source's left-to-right orientation:
for a multiplicative `f` and squarefree `n`, the Möbius-weighted divisor sum equals
`∏ p ∈ n.primeFactors, (1 - f p)`. -/
theorem mobius_mul_sum_divisors_eq_prod_primeFactors_of_squarefree {R : Type u} [CommRing R]
    (f : ArithmeticFunction R) (hf : f.IsMultiplicative) {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, μ d * f d = ∏ p ∈ n.primeFactors, (1 - f p) := (hf.prodPrimeFactors_one_sub_of_squarefree f hn).symm

/-- For a multiplicative arithmetic function `f` and a nonzero `n`, the sum of `μ d * f d` over the
squarefree divisors of `n` equals `∏ p ∈ n.primeFactors, (1 - f p)`. This is the
squarefree-divisor view of the Möbius-weighted sum: the terms with `μ d ≠ 0` are exactly the
squarefree divisors of `n`. -/
theorem sum_divisors_squarefree_eq_prodPrimeFactors_one_sub {R : Type u} [CommRing R]
    (f : ArithmeticFunction R) (hf : f.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors with Squarefree d, μ d * f d = ∏ p ∈ n.primeFactors, (1 - f p) := by
      rw [← mobius_mul_sum_divisors_eq_prod_primeFactors f hf hn]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro d hd hnot
      have hnotsq : ¬Squarefree d := fun hs ↦ hnot (Finset.mem_filter.mpr ⟨hd, hs⟩)
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnotsq]

end ArithmeticFunction.IsMultiplicative

#check @IsMultiplicative.mobius_mul_sum_divisors_eq_prod_primeFactors
#check @IsMultiplicative.mobius_mul_sum_divisors_eq_prod_primeFactors_of_squarefree
#check @IsMultiplicative.sum_divisors_squarefree_eq_prodPrimeFactors_one_sub

end
