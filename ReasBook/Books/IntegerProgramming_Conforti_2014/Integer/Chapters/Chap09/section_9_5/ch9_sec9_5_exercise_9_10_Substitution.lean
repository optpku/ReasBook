/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Recovery

/-! Exercise 9.10. Bit lengths of the actual reduced rational system used by
BranchSearch.enumerate, after substituting an integer for the first variable.
These estimates concern data size, not the time to perform arithmetic. -/
namespace FlatnessBits.BranchSearch

private lemma product_size (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

private lemma difference_size (u v : ℤ) :
    (u - v).natAbs.size ≤ u.natAbs.size + v.natAbs.size + 1 := by
  rw [Nat.size_le, pow_succ, Nat.mul_two]
  apply lt_of_le_of_lt (Int.natAbs_sub_le u v)
  exact Nat.add_lt_add
    ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    ((Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

private lemma reduced_size (u v : ℤ) (hv : v ≠ 0) :
    EncodingSize.rational (Rat.divInt u v) ≤ u.natAbs.size + v.natAbs.size + 1 := by
  have hd : (Rat.divInt u v).den ≤ v.natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd u v) hv
  have hn : (Rat.divInt u v).num.natAbs ≤ u.natAbs := by
    by_cases hu : u = 0
    · rw [(Rat.divInt_eq_zero hv).mpr hu, hu]
      simp
    exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd u hv) hu
  rw [EncodingSize.rational_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.size_le_size hn) (Nat.size_le_size hd)) _

theorem substituted_rhs_size (a b : ℚ) (k : ℤ) :
    EncodingSize.rational (b - a * k) ≤
      2 * EncodingSize.rational a + 2 * EncodingSize.rational b + EncodingSize.integer k := by
  have ha : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hb : (b.den : ℤ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  have hq : b - a * k =
      Rat.divInt (b.num * a.den - a.num * k * b.den) (b.den * (a.den : ℤ)) := by
    calc
      _ = Rat.divInt b.num b.den -
          Rat.divInt a.num a.den * Rat.divInt k 1 := by
            rw [Rat.num_divInt_den, Rat.num_divInt_den, Rat.intCast_eq_divInt]
      _ = _ := by rw [Rat.divInt_mul_divInt, mul_one, Rat.divInt_sub_divInt _ _ hb ha]
  rw [hq]
  refine (reduced_size _ _ (mul_ne_zero hb ha)).trans ?_
  have h := difference_size (b.num * (a.den : ℤ)) (a.num * k * (b.den : ℤ))
  simp only [Int.natAbs_mul, Int.natAbs_natCast, EncodingSize.rational_eq,
    EncodingSize.integer_eq] at h ⊢
  have h₁ := product_size b.num.natAbs a.den
  have h₂ := product_size a.num.natAbs k.natAbs
  have h₃ := product_size (a.num.natAbs * k.natAbs) b.den
  have h₄ := product_size b.den a.den
  omega

variable {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (k : ℤ)

/-- A direct estimate, linear in the old length and in the number of times
the substituted integer occurs on the right-hand side. -/
theorem substitution_size_rows :
    rational_linear_system_encoding_size (Matrix.of fun i j ↦ A i (Fin.succ (j : Fin n)))
      (fun i ↦ b i - A i 0 * k) ≤
      2 * rational_linear_system_encoding_size A b + m * EncodingSize.integer k := by
  unfold rational_linear_system_encoding_size rational_matrix_encoding_size EncodingSize.rationalVector
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    show m * EncodingSize.integer k = ∑ _ : Fin m, EncodingSize.integer k by simp,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_succ (fun j ↦ EncodingSize.rational (A i j))]
  have h := substituted_rhs_size (A i 0) (b i) k
  omega

theorem substitution_size :
    rational_linear_system_encoding_size (Matrix.of fun i j ↦ A i (Fin.succ (j : Fin n)))
      (fun i ↦ b i - A i 0 * k) ≤
      rational_linear_system_encoding_size A b * (EncodingSize.integer k + 8) := by
  have hm : m ≤ rational_linear_system_encoding_size A b :=
    (vector_size_ge b).trans (Nat.le_add_left _ _)
  refine (substitution_size_rows A b k).trans ?_
  rw [Nat.mul_add]
  have h := Nat.mul_le_mul_right (EncodingSize.integer k) hm
  omega

end FlatnessBits.BranchSearch
