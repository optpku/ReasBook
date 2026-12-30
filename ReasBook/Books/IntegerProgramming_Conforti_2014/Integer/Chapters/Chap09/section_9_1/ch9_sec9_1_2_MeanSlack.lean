/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexMean

/-! Quantitative bounds at the mean of the actual list of vertices.
The list length counts duplicate intersections with their multiplicities. -/
namespace FlatnessBits.MeanSlack
open scoped Matrix
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

private theorem sum_slack (i : Fin m) (xs : List (Fin n → ℚ)) (hne : xs ≠ []) :
    (xs.map fun y ↦ b i - (A *ᵥ y) i).sum =
      (xs.length : ℚ) * (b i - (A *ᵥ WordMean.mean xs) i) := by
  let total (ys : List (Fin n → ℚ)) := fun j ↦ (ys.map fun x ↦ x j).sum
  have ht : (xs.map fun y ↦ b i - (A *ᵥ y) i).sum =
      (xs.length : ℚ) * b i - (A *ᵥ total xs) i := by
    clear hne
    induction xs with
    | nil => simp [total, Matrix.mulVec, dotProduct]
    | cons x xs ih =>
      have e : total (x :: xs) = x + total xs := by ext; simp [total]
      rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one,
        e, Matrix.mulVec_add, Pi.add_apply]
      ring
  have hn : (xs.length : ℚ) ≠ 0 := by exact_mod_cast List.length_pos_iff.mpr hne |>.ne'
  have hm : (xs.length : ℚ) • WordMean.mean xs = total xs := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, WordMean.mean, total]
    field_simp
  rw [ht, mul_sub, ← hm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

theorem row_bound (i : Fin m) (x : Fin n → ℚ) (hx : x ∈ VertexList.points A b) :
    b i - (A *ᵥ x) i ≤ ((VertexList.points A b).length : ℚ) *
      (b i - (A *ᵥ VertexMean.center A b) i) := by
  rw [VertexMean.center, ← sum_slack A b i _ (List.ne_nil_of_mem hx)]
  apply List.single_le_sum
  · intro t ht
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    have h := (VertexTest.feasible_iff A b y).mpr (VertexList.mem A b y hy)
    rw [VertexTest.feasible, decide_eq_true_eq] at h
    exact sub_nonneg.mpr (h i)
  · exact List.mem_map_of_mem hx

private theorem mean_abs (xs : List (Fin n → ℚ)) (j : Fin n) (R : ℚ)
    (hne : xs ≠ []) (h : ∀ y ∈ xs, |y j| ≤ R) : |WordMean.mean xs j| ≤ R := by
  have ht : |(xs.map fun y ↦ y j).sum| ≤ R * xs.length := by
    clear hne
    induction xs with
    | nil => simp
    | cons y ys ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add,
        mul_one, add_comm (_ * _)]
      exact (abs_add_le _ _).trans (add_le_add (h y List.mem_cons_self)
        (ih (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))))
  have hn : 0 < (xs.length : ℚ) := by exact_mod_cast List.length_pos_iff.mpr hne
  rw [WordMean.mean, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  exact ht

theorem distance_bound (x : Fin n → ℚ) (hx : x ∈ VertexList.points A b) (k : ℕ)
    (h : ∀ y ∈ VertexList.points A b, ∀ j, |y j| ≤ (2 : ℚ) ^ k) :
    (∑ j, (x j - VertexMean.center A b j)^2) ≤ (2 : ℚ)^(2*k + n + 2) := by
  have he (j : Fin n) : |x j - VertexMean.center A b j| ≤ 2 * (2 : ℚ)^k := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (h x hx j)
      (mean_abs _ j _ (List.ne_nil_of_mem hx) (fun y hy ↦ h y hy j)))
  have hn : (n : ℚ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    _ ≤ ∑ _j : Fin n, (2 * (2 : ℚ)^k)^2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (he j) 2
    _ = (n : ℚ) * (2 * (2 : ℚ)^k)^2 := by simp
    _ ≤ (2 : ℚ)^n * (2 * (2 : ℚ)^k)^2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    _ = _ := by rw [pow_add, pow_add, Nat.mul_comm 2 k, pow_mul]; ring

end FlatnessBits.MeanSlack
