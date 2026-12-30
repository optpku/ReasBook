/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundingSearch

/-! Entries in all generated lists through the first successful level.
The reference quantity is the number of tested candidates, including the hit.
There is no bound here on that number in terms of the original input. -/

namespace FlatnessBits.GridVolume
open RationalGrid RoundingSearch

private theorem last_level (d k c : ℕ)
    (h : (∑ j ∈ Finset.range k, ((2 * j + 1) * j) ^ d) < c) :
    ((2 * k + 1) * k) ^ d ≤ 6 ^ d * c := by
  have hc : 0 < c := (Nat.zero_le _).trans_lt h
  match k with
  | 0 | 1 =>
    exact (Nat.pow_le_pow_left (by decide) d).trans (Nat.le_mul_of_pos_right _ hc)
  | j + 2 =>
    have hl : (2 * (j + 2) + 1) * (j + 2) ≤ 6 * ((2 * (j + 1) + 1) * (j + 1)) := by nlinarith
    have hp : ((2 * (j + 1) + 1) * (j + 1)) ^ d ≤ c := by
      rw [Finset.sum_range_succ] at h
      exact (Nat.le_add_left _ _).trans h.le
    exact (Nat.pow_le_pow_left hl d).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hp)

theorem count (n k c : ℕ)
    (h : (∑ j ∈ Finset.range k, ((2 * j + 1) * j) ^ (n * n + n)) < c) :
    (∑ j ∈ Finset.range (k + 1), ((2 * j + 1) * j) ^ (n * n + n)) ≤ (1 + 6 ^ (n * n + n)) * c := by
  rw [Finset.sum_range_succ, add_mul 1 _ c, one_mul]
  exact Nat.add_le_add h.le (last_level _ _ _ h)

theorem scalars (n k c : ℕ)
    (h : (∑ j ∈ Finset.range k, ((2 * j + 1) * j) ^ (n * n + n)) < c)
    (hz : n = 0 → k = 0) :
    (∑ j ∈ Finset.range (k + 1), ((2 * j + 1) * j)) ≤ (1 + 6 ^ (n * n + n)) * c := by
  by_cases hn : n = 0
  · simp [hz hn]
  apply le_trans _ (count n k c h)
  exact Finset.sum_le_sum fun j _ ↦ Nat.le_self_pow (by omega) _

/-- The zero-dimensional data type has only one element. It is already
present in the level-zero list, whose length is the empty power. -/
theorem level_zero {m : ℕ} (A : Matrix (Fin m) (Fin 0) ℚ) (b : Fin m → ℚ)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b)) :
    level A b hi hk = 0 := by
  obtain ⟨k,hk'⟩ := (termination A b).mpr ⟨hi,hk⟩
  obtain ⟨p,_,hp⟩ := (trial_some_iff A b k).mp hk'
  have hlen : (grid 0 0).length = 1 := by rw [grid_length]; rfl
  obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp hlen
  have he : q = p := Subsingleton.elim _ _
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min'
  exact (trial_some_iff A b 0).mpr ⟨p, by simp [hq, he], hp⟩

theorem generated {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b)) (c : ℕ)
    (h : (∑ j ∈ Finset.range (level A b hi hk), (grid n j).length) < c) :
    (∑ j ∈ Finset.range (level A b hi hk + 1), (grid n j).length) ≤ (1 + 6 ^ (n * n + n)) * c ∧
    (∑ j ∈ Finset.range (level A b hi hk + 1), (RationalGrid.scalars j).length) ≤
      (1 + 6 ^ (n * n + n)) * c := by
  simp only [grid_length, scalars_length] at h ⊢
  refine ⟨count _ _ _ h, scalars _ _ _ h ?_⟩
  rintro rfl
  exact level_zero A b hi hk

end FlatnessBits.GridVolume
