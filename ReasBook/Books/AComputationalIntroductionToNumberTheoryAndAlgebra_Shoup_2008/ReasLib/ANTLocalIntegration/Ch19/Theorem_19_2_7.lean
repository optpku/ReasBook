/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Definition_19_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_2_6
public import Mathlib.NumberTheory.Divisors

/-!
# Theorem 19.2.7: `q ^ l = ∑ k ∣ l, k · Π_F(k)`

Over a finite field `F` with `q` elements, the source's count `Π_F(k)` of monic irreducible
polynomials of degree `k` satisfies `q ^ l = ∑ k ∈ l.divisors, k * Π_F(k)` for every
`l ≥ 1`. In Lean, `q` is `Fintype.card F` and `Π_F(k)` is
`Polynomial.numberOfMonicIrreducibles F k`.
-/

@[expose] public section

universe u

open Polynomial

namespace Ch19

/-- Theorem 19.2.7 (equation (19.1); the source image labels it Theorem 19.11). For every
`l ≥ 1`, the cardinality `q = Fintype.card F` of the finite field `F` satisfies
`q ^ l = ∑ k ∈ l.divisors, k * Polynomial.numberOfMonicIrreducibles F k`, i.e. `q ^ l` is the
sum of `k · Π_F(k)` over all positive divisors `k` of `l`, where `Π_F(k)` is the number of monic
irreducible polynomials in `F[X]` of degree `k`. -/
theorem card_pow_eq_sum_divisors_mul_numberOfMonicIrreducibles (F : Type u) [Field F] [Fintype F]
    (l : ℕ) (hl : 0 < l) :
    Fintype.card F ^ l =
      ∑ k ∈ l.divisors, k * Polynomial.numberOfMonicIrreducibles F k :=
  by
    have hprod (k : ℕ) : (monicIrreducibleProduct F k).Monic := by
      unfold monicIrreducibleProduct
      exact monic_prod_of_monic _ _ (fun p _ ↦ p.1.monic)
    have hdeg (k : ℕ) : (monicIrreducibleProduct F k).natDegree =
        k * Polynomial.numberOfMonicIrreducibles F k := by
      unfold monicIrreducibleProduct Polynomial.numberOfMonicIrreducibles
      rw [natDegree_prod_of_monic _ _ (fun p _ ↦ p.1.monic)]
      simp only [MonicDegreeEq.natDegree, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.mul_comm, Nat.cast_id]
    have h := congrArg natDegree (X_pow_card_pow_sub_X_eq_prod_monicIrreducible F l hl)
    rw [natDegree_prod_of_monic _ _ (fun k _ ↦ hprod k)] at h
    simp only [hdeg] at h
    rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq F hl.ne' Fintype.one_lt_card] at h
    exact h

/-- Equating degrees on both sides of the factorization
`X ^ (q ^ l) - X = ∏ k ∈ l.divisors, P k` of Theorem 19.2.6 gives
`(X ^ (q ^ l) - X).natDegree = ∑ k ∈ l.divisors, k * Π_F(k)`, where `q = Fintype.card F`,
`P k` is the product of the monic irreducible polynomials of degree `k`, and
`Π_F(k) = Polynomial.numberOfMonicIrreducibles F k`. -/
theorem natDegree_X_pow_card_pow_sub_X_eq_sum_monicIrreducible (F : Type u) [Field F] [Fintype F]
    (l : ℕ) (hl : 0 < l) :
    (X ^ (Fintype.card F ^ l) - X : F[X]).natDegree =
      ∑ k ∈ l.divisors, k * Polynomial.numberOfMonicIrreducibles F k :=
  by
    have hprod (k : ℕ) : (monicIrreducibleProduct F k).Monic := by
      unfold monicIrreducibleProduct
      exact monic_prod_of_monic _ _ (fun p _ ↦ p.1.monic)
    have hdeg (k : ℕ) : (monicIrreducibleProduct F k).natDegree =
        k * Polynomial.numberOfMonicIrreducibles F k := by
      unfold monicIrreducibleProduct Polynomial.numberOfMonicIrreducibles
      rw [natDegree_prod_of_monic _ _ (fun p _ ↦ p.1.monic)]
      simp only [MonicDegreeEq.natDegree, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.mul_comm, Nat.cast_id]
    have h := congrArg natDegree (X_pow_card_pow_sub_X_eq_prod_monicIrreducible F l hl)
    rw [natDegree_prod_of_monic _ _ (fun k _ ↦ hprod k)] at h
    simp only [hdeg] at h
    exact h

end Ch19

end
