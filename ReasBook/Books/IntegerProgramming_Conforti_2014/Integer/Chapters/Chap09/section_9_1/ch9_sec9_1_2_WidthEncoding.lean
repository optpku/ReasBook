/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InitialCenter

/-! Integer direction length from the coordinate estimate on an interior
ball. The dimension-dependent coefficient is used only in the proof. -/
namespace FlatnessBits.WidthEncoding
open Polynomial

theorem coordinate (z : ℤ) (B : ℝ) (e : ℕ) (h : |(z : ℝ)| ≤ B * 2 ^ e) :
    EncodingSize.integer z ≤ ⌈B⌉₊.size + e + 1 := by
  have hb : B < (2 : ℝ) ^ ⌈B⌉₊.size :=
    lt_of_le_of_lt (Nat.le_ceil B) (by exact_mod_cast Nat.lt_size_self ⌈B⌉₊)
  have hz : (z.natAbs : ℝ) < 2 ^ (⌈B⌉₊.size + e) := by
    rw [pow_add, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact h.trans_lt (mul_lt_mul_of_pos_right hb (by positivity))
  rw [EncodingSize.integer_eq]
  exact Nat.add_le_add_right (Nat.size_le.mpr (by exact_mod_cast hz)) 1

theorem bounded (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ),
    (∀ i, |(d i : ℝ)| ≤ flat_direction_bound n * 2 ^ (2 * InitialCenter.exponent A b)) →
    EncodingSize.integerVector d ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := InitialCenter.uniform
  refine ⟨C n * (C ⌈flat_direction_bound n⌉₊.size + 2 * p.comp (C n + X) + 1), ?_⟩
  intro m A b d h
  calc
    _ ≤ ∑ _i : Fin n, (⌈flat_direction_bound n⌉₊.size + 2 * p.eval (VertexBudget.size A b) + 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (coordinate _ _ _ (h i)).trans (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hp A b)) _) _)
    _ = _ := by
      simp [VertexBudget.size]

end FlatnessBits.WidthEncoding
