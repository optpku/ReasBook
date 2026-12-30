/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.FromReduction

/-! Sizes in the two branches of Remark 9.9. The bounds include both
integer change matrices. They do not charge arithmetic as a single step. -/
open scoped Matrix

namespace FlatnessBits.AnswerSize
open EncodingSize Columns RestoreSize

theorem round_num (q : ℚ) : (round q).natAbs ≤ q.num.natAbs := by
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have h : |q| ≤ |(q.num : ℚ)| := by
    calc
      _ = |(q.num : ℚ) / q.den| := by rw [Rat.num_div_den]
      _ ≤ _ := by
        rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (q.den : ℚ))]
        exact div_le_self (abs_nonneg _) hd
  by_contra! he
  have hi : |q.num| + 1 ≤ |round q| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    omega
  have hr : |(q.num : ℚ)| + 1 ≤ |(round q : ℚ)| := by exact_mod_cast hi
  have hdiff := abs_sub_abs_le_abs_sub (round q : ℚ) q
  rw [abs_sub_comm (round q : ℚ) q] at hdiff
  linarith [abs_sub_round q]

theorem round_size (q : ℚ) : EncodingSize.integer (round q) ≤ EncodingSize.rational q := by
  rw [integer_eq, rational_eq]
  have := Nat.size_le_size (round_num q)
  omega

variable {n : ℕ} (a : Fin n → ℚ) (U V : ZMatrix n)

def coordinates : Fin n → ℤ := fun i ↦ round ((U.map (Int.castRingHom ℚ) *ᵥ a) i)

theorem coordinate_size (i : Fin n) :
    EncodingSize.integer (coordinates a U i) ≤
      3 + 2 * (rationalVector a + integerVector (U i)) := by
  apply (round_size _).trans
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
    mul_comm] using ReducedSize.dot_size a (U i)

def coordinateBound : ℕ := n * (3 + 2 * rationalVector a) + 2 * matrixSize U

theorem coordinates_size : integerVector (coordinates a U) ≤ coordinateBound a U := by
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ coordinate_size a U i)).trans
  simp only [mul_add, ← add_assoc, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, coordinateBound,
    matrixSize]
  exact le_rfl

def pointBound : ℕ := n * (matrixSize V + n + coordinateBound a U)

theorem point_size : integerVector (RoundPoint.point a U V) ≤ pointBound a U V := by
  have hz : integerVector (0 : Fin n → ℤ) = n := by
    simp [integerVector, integer_eq]
  have h := coordinates_size a U
  calc
    _ ≤ ∑ _i : Fin n, (matrixSize V + n + coordinateBound a U) := by
      apply Finset.sum_le_sum
      intro i _
      apply (RestoreSize.subtotal V 0 (coordinates a U) i Finset.univ).trans
      unfold RestoreSize.inputSize
      omega
    _ = _ := by simp [pointBound]

theorem test_size (C : Shape n) :
    EncodingSize.rational (PointTest.energy C a (RoundPoint.point a U V)) ≤
      3 + 2 * (n * (3 + 2 * (rational_linear_system_encoding_size C a + pointBound a U V))) := by
  apply (PointTest.energy_size _ _ _).trans
  unfold PointTest.inputSize
  have := point_size a U V
  gcongr

theorem output_bits (C : Shape n) :
    (encodeAnswer (FromReduction.solve C a U V)).length ≤
      2 * max (pointBound a U V) (matrixSize U) + 1 := by
  have hp := (point_size a U V).trans (le_max_left _ (matrixSize U))
  have hd (i : Fin n) := (row_size U i).trans (le_max_right (pointBound a U V) _)
  unfold FromReduction.solve
  dsimp only
  split
  · rw [encodeAnswer, List.length_cons, vector_bits]
    omega
  · split
    · rw [encodeAnswer, List.length_cons, vector_bits]
      omega
    · rename_i i _
      rw [encodeAnswer, List.length_cons, vector_bits]
      have := hd i
      omega

end FlatnessBits.AnswerSize
