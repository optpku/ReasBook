/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WidthEncoding

/-! Uniform length estimate for Theorem 9.7(2). A dyadic majorant
bounds the number of bits of the dimension-dependent flatness constant. -/
namespace FlatnessBits.UniformWidth
open Polynomial

theorem majorant (n : ℕ) : flat_direction_bound n ≤ (2 : ℝ) ^ (2 * n + n * n) := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have ha : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast h
  have hb : (n : ℝ) ≤ 2 ^ n := (le_add_of_nonneg_right zero_le_one).trans ha
  have he : ((n * (n - 1) : ℕ) : ℝ) / 4 ≤ ((n * n : ℕ) : ℝ) := by
    refine (div_le_self (by positivity) (by norm_num : (1 : ℝ) ≤ 4)).trans ?_
    exact_mod_cast Nat.mul_le_mul_left n (Nat.sub_le n 1)
  rw [flat_direction_bound, pow_add, two_mul, pow_add, ← Real.rpow_natCast (2 : ℝ) (n * n)]
  exact mul_le_mul (mul_le_mul hb ha (by positivity) (by positivity))
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he) (Real.rpow_nonneg (by norm_num) _) (by positivity)

theorem bits (n : ℕ) : ⌈flat_direction_bound n⌉₊.size ≤ 2 * n + n * n + 1 := by
  have h : ⌈flat_direction_bound n⌉₊ ≤ 2 ^ (2 * n + n * n) := by
    apply Nat.ceil_le.mpr
    exact_mod_cast majorant n
  rw [Nat.size_le, pow_succ]
  have hp : 0 < 2 ^ (2 * n + n * n) := by positivity
  omega

theorem uniform : ∃ p : Polynomial ℕ, ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ),
    (∀ i, |(d i : ℝ)| ≤ flat_direction_bound n * 2 ^ (2 * InitialCenter.exponent A b)) →
    EncodingSize.integerVector d ≤ p.eval (VertexBudget.size A b) := by
  obtain ⟨p, hp⟩ := InitialCenter.uniform
  refine ⟨X * (2 * X + X * X + 1 + 2 * p + 1), ?_⟩
  intro m n A b d h
  let s := VertexBudget.size A b
  have hn : n ≤ s := Nat.le_add_right _ _
  have ha := (bits n).trans (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 2 hn) (Nat.mul_le_mul hn hn)) 1)
  have hb := Nat.mul_le_mul_left 2 (hp A b)
  rw [EncodingSize.integerVector_eq_sum]
  calc
    _ ≤ ∑ _i : Fin n, (2 * s + s * s + 1 + 2 * p.eval s + 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (WidthEncoding.coordinate _ _ _ (h i)).trans (Nat.add_le_add_right
        (Nat.add_le_add ha hb) 1)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        eval_mul, eval_add, eval_X, eval_ofNat, eval_one]
      exact Nat.mul_le_mul_right _ hn

end FlatnessBits.UniformWidth
