/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.VarianceLowerBoundProjection
import Mathlib.Algebra.Order.Chebyshev

/-! A finite comparison of two disjoint sets of rows. This is the
quantitative condition needed to turn the first-order projection bound
into a uniform cubic variance bound. -/
namespace Paper
namespace VarianceLowerBound

/-- The difference of row sums is controlled by the squared norm of the
underlying function when the row pairs have disjoint endpoints. -/
theorem squared_sum_row_gaps_le {k n : ℕ} (a b : Fin k ↪ Fin n)
    (hab : ∀ i j, a i ≠ b j) (f : Fin n → ℝ) :
    (∑ i : Fin k, (f (a i)-f (b i)))^2 ≤
      2*(k:ℝ)*(∑ x : Fin n, f x^2) := by
  classical
  let A := (Finset.univ : Finset (Fin k)).map a
  let B := (Finset.univ : Finset (Fin k)).map b
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hy
    exact hab i j hj.symm
  have hsubset : A ∪ B ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  have hsum :
      (∑ i : Fin k, f (a i)^2) + (∑ i : Fin k, f (b i)^2) ≤
        ∑ x : Fin n, f x^2 := by
    calc
      _ = ∑ x ∈ A ∪ B, f x^2 := by
        rw [Finset.sum_union hdisj]
        simp only [A, B, Finset.sum_map]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun x _ _ ↦ sq_nonneg (f x))
  have hpair : (∑ i : Fin k, (f (a i)-f (b i))^2) ≤
      2*((∑ i : Fin k, f (a i)^2)+(∑ i : Fin k, f (b i)^2)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ ↦ by nlinarith [sq_nonneg (f (a i)+f (b i))])
  calc
    _ ≤ (k:ℝ)*(∑ i : Fin k, (f (a i)-f (b i))^2) := by
      simpa using (sq_sum_le_card_mul_sum_sq
        (s := (Finset.univ : Finset (Fin k))) (f := fun i ↦ f (a i)-f (b i)))
    _ ≤ (k:ℝ)*(2*((∑ i : Fin k, f (a i)^2)+(∑ i : Fin k, f (b i)^2))) :=
      mul_le_mul_of_nonneg_left hpair (Nat.cast_nonneg _)
    _ ≤ (k:ℝ)*(2*(∑ x : Fin n, f x^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by norm_num)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- A sum of paired row gaps at least δ n yields row variance at least δ²/2. -/
theorem rowVariance_ge_of_row_gaps (kind : PairKind) (l n : ℕ) (hn : 0 < n)
    {k : ℕ} (a b : Fin k ↪ Fin n) (hab : ∀ i j, a i ≠ b j) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgap : δ*(n:ℝ) ≤ ∑ i : Fin k, (rowMean kind l n (a i)-rowMean kind l n (b i))) :
    δ^2/2 ≤ rowVariance kind l n := by
  let f := centeredRow kind l n
  have hgap' : δ*(n:ℝ) ≤ ∑ i : Fin k, (f (a i)-f (b i)) := by
    simpa only [f, centeredRow, sub_sub_sub_cancel_right] using hgap
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hkNat : k ≤ n := by simpa using Fintype.card_le_of_injective a a.injective
  have hk : (k:ℝ) ≤ n := by exact_mod_cast hkNat
  have hsq := pow_le_pow_left₀ (mul_nonneg hδ hnR.le) hgap' 2
  have hnorm : 0 ≤ ∑ x : Fin n, f x^2 := Finset.sum_nonneg (fun x _ ↦ sq_nonneg _)
  have h := calc
    (δ*(n:ℝ))^2 ≤ (∑ i : Fin k, (f (a i)-f (b i)))^2 := hsq
    _ ≤ 2*(k:ℝ)*(∑ x : Fin n, f x^2) := squared_sum_row_gaps_le a b hab f
    _ ≤ 2*(n:ℝ)*(∑ x : Fin n, f x^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hnorm
  change δ^2/2 ≤ (∑ x : Fin n, f x^2)/(n:ℝ)
  apply (le_div_iff₀ hnR).2
  apply (le_of_mul_le_mul_left ?_ hnR)
  calc
    (n:ℝ)*(δ^2/2*(n:ℝ)) = (δ*(n:ℝ))^2/2 := by ring
    _ ≤ (2*(n:ℝ)*(∑ x : Fin n, f x^2))/2 := by linarith
    _ = (n:ℝ)*(∑ x : Fin n, f x^2) := by ring

/-- The finite paired-row condition suffices for the needed m³ variance bound. -/
theorem cubic_variance_of_row_gaps (kind : PairKind) (l m n : ℕ) (hm : 2 ≤ m) (hn : 0 < n)
    {k : ℕ} (a b : Fin k ↪ Fin n) (hab : ∀ i j, a i ≠ b j) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgap : δ*(n:ℝ) ≤ ∑ i : Fin k, (rowMean kind l n (a i)-rowMean kind l n (b i))) :
    (δ^2/8)*(m:ℝ)^3 ≤ variance kind l m n := by
  have h := cubic_variance_of_row_bound kind l m n hm hn (δ^2/2)
    (div_nonneg (sq_nonneg _) (by norm_num))
    (rowVariance_ge_of_row_gaps kind l n hn a b hab δ hδ hgap)
  convert h using 1 <;> ring

end VarianceLowerBound
end Paper
