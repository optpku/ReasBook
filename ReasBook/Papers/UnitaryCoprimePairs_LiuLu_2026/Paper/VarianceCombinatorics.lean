/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.Variance
import UnitaryCoprimePairs_LiuLu_2026.Paper.LocalProofExtensions
import UnitaryCoprimePairs_LiuLu_2026.Paper.SharedResourceBridges
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact finite-sum interfaces for the paper's equation (3.7).
No independence or asymptotic variance formula is assumed. -/
namespace Paper
namespace VarianceCombinatorics

open LocalProofExtensions

/-- Finite averaging commutes with an arbitrary finite sum. -/
theorem average_finset_sum {ι : Type*} {m n : ℕ} (s : Finset ι)
    (f : ι → Sample m n → ℝ) :
    average (fun x => ∑ a ∈ s, f a x) = ∑ a ∈ s, average (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [average]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [average_add, ih]

/-- The model's nested ordered-index sum is exactly the parsed distinct-pair sum. -/
theorem count_eq_sum_distinctPairs (kind : PairKind) (l m n : ℕ)
    (x : Sample m n) :
    count kind l m n x = ∑ p ∈ distinctPairs m, indicator kind l x p.1 p.2 := by
  unfold count distinctPairs
  rw [Finset.sum_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-- The expectation is the sum of the individual pair means. -/
theorem expectation_eq_sum_pairMean (kind : PairKind) (l m n : ℕ) :
    expectation kind l m n = ∑ p ∈ distinctPairs m, pairMean kind l m n p := by
  change average (fun x : Sample m n => count kind l m n x) = _
  simp_rw [count_eq_sum_distinctPairs]
  rw [average_finset_sum]
  rfl

/-- Squaring the actual count yields the actual double sum of pair products. -/
theorem count_sq_eq_double_sum (kind : PairKind) (l m n : ℕ) (x : Sample m n) :
    count kind l m n x ^ 2 =
      ∑ p ∈ distinctPairs m, ∑ q ∈ distinctPairs m,
        indicator kind l x p.1 p.2 * indicator kind l x q.1 q.2 := by
  rw [count_eq_sum_distinctPairs, pow_two, Finset.sum_mul_sum]

/-- Averaging the expanded square gives the complete pair-moment sum. -/
theorem secondMoment_eq_sum_pairMoment (kind : PairKind) (l m n : ℕ) :
    average (fun x : Sample m n => count kind l m n x ^ 2) =
      ∑ p ∈ distinctPairs m, ∑ q ∈ distinctPairs m, pairMoment kind l m n p q := by
  simp_rw [count_sq_eq_double_sum]
  rw [average_finset_sum]
  simp_rw [average_finset_sum]
  rfl

/-- The finite variance equals the full covariance double sum, before any
independence cancellation. The sample only needs n>0. -/
theorem variance_eq_allCovariance (kind : PairKind) (l m n : ℕ) (hn : 0 < n) :
    variance kind l m n = allCovariance kind l m n := by
  rw [variance_eq_second_moment_sub_square kind l m n hn,
    secondMoment_eq_sum_pairMoment, expectation_eq_sum_pairMean]
  simp [allCovariance, pairCovariance, pow_two,
    Finset.sum_mul_sum, Finset.sum_sub_distrib]

/-- Once a genuine independence argument has established the stated pair
factorization, finite-sum cancellation removes all disjoint edge pairs.
This intermediate lemma is not exported as a proof of entry22 by itself. -/
theorem allCovariance_eq_overlapping_of_pair_factorization
    (kind : PairKind) (l m n : ℕ)
    (h : ∀ p ∈ distinctPairs m, ∀ q ∈ distinctPairs m, ¬ endpointOverlap p q →
      pairMoment kind l m n p q = pairMean kind l m n p * pairMean kind l m n q) :
    allCovariance kind l m n = overlappingCovariance kind l m n := by
  unfold allCovariance overlappingCovariance
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  by_cases ho : endpointOverlap p q
  · simp [ho]
  · simp [ho, pairCovariance, h p hp q hq ho]

/-- Splitting the covariance summand gives the two starred sums in (3.7). -/
theorem overlappingCovariance_eq_moment_sub_meanProduct (kind : PairKind)
    (l m n : ℕ) :
    overlappingCovariance kind l m n =
      overlappingMoment kind l m n - overlappingMeanProduct kind l m n := by
  unfold overlappingCovariance overlappingMoment overlappingMeanProduct pairCovariance
  have hite (p : Prop) [Decidable p] (a b : ℝ) :
      (if p then a-b else 0) = (if p then a else 0) - (if p then b else 0) := by
    by_cases h : p <;> simp [h]
  simp_rw [hite, Finset.sum_sub_distrib]

/-- Concrete independence cancellation, with no additional statistical premise. -/
theorem allCovariance_eq_overlappingCovariance (kind : PairKind) (l m n : ℕ)
    (hn : 0 < n) : allCovariance kind l m n = overlappingCovariance kind l m n := by
  apply allCovariance_eq_overlapping_of_pair_factorization kind l m n
  intro p _ q _ ho
  exact pairMoment_eq_product_of_disjoint kind l m n hn p q ho

/-- The actual finite sample variance reduces to the overlap covariance sum. -/
theorem variance_eq_overlappingCovariance (kind : PairKind) (l m n : ℕ)
    (hn : 0 < n) : variance kind l m n = overlappingCovariance kind l m n :=
  (variance_eq_allCovariance kind l m n hn).trans
    (allCovariance_eq_overlappingCovariance kind l m n hn)

/-- Complete closed proof of the source-facing parsed Remark2.2.5 (equation3.7).
All source conditions are retained; the proof applies to the actual finite model. -/
theorem entry22_proof : Paper.entry22 := by
  intro l m n _ _ hn _
  have hn0 : 0 < n := by omega
  refine ⟨variance_eq_second_moment_sub_square .semi l m n hn0,
    variance_eq_allCovariance .semi l m n hn0, ?_,
    variance_eq_overlappingCovariance .semi l m n hn0, ?_⟩
  · intro p _ q _ ho
    exact pairMoment_eq_product_of_disjoint .semi l m n hn0 p q ho
  · exact (variance_eq_overlappingCovariance .semi l m n hn0).trans
      (overlappingCovariance_eq_moment_sub_meanProduct .semi l m n)

end VarianceCombinatorics
end Paper
