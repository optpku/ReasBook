/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.GeometryBridge
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionSize

/-! Exact verification of a proposed integer point using the book's E(C,a). -/
open scoped Matrix
open FlatnessSupport FlatnessGeometry

namespace FlatnessBits.PointTest
variable {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ) (x : Fin n → ℤ)

def row (i : Fin n) : ℚ :=
  ∑ j, C i j * ((x j : ℚ) - a j)

def energy : ℚ := ∑ i, (row C a x i) ^ 2

def check : Bool := decide (energy C a x ≤ 1)

theorem check_iff :
    check C a x = true ↔ Int.cast ∘ x ∈ FlatnessGeometry.E C a := by
  rw [check, decide_eq_true_eq, mem_E, euclideanNorm, EuclideanSpace.norm_eq, Real.sqrt_le_one]
  have h : (energy C a x : ℝ) =
      ∑ i, ((C.map (Rat.castHom ℝ) *ᵥ (Int.cast ∘ x - fun j ↦ (a j : ℝ))) i) ^ 2 := by
    unfold energy row
    push_cast
    rfl
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← h]
  exact_mod_cast Iff.rfl

open ReducedSize

/-- Total encoding size, including the proposed witness. -/
def inputSize : ℕ := rational_linear_system_encoding_size C a + EncodingSize.integerVector x

private theorem sum_height (f : Fin n → ℚ) (w : Fin n → ℕ)
    (hw : ∀ j, height (f j) + 1 ≤ w j) (s : Finset (Fin n)) :
    height (∑ j ∈ s, f j) ≤ 1 + ∑ j, w j := by
  have aux (t : Finset (Fin n)) : height (∑ j ∈ t, f j) ≤ 1 + ∑ j ∈ t, w j := by
    induction t using Finset.induction_on with
    | empty => simp [height]
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have := hw i
      exact (height_add _ _).trans (by omega)
  exact (aux s).trans (Nat.add_le_add_left
    (Finset.sum_le_sum_of_subset (Finset.subset_univ s)) _)

private theorem height_le_rat (q : ℚ) : height q + 1 ≤ EncodingSize.rational q := by
  rw [EncodingSize.rational_eq, height]
  omega

private theorem size_of_height {q : ℚ} {b : ℕ} (h : height q ≤ b) :
    EncodingSize.rational q ≤ 1 + 2 * b := by
  rw [EncodingSize.rational_eq]
  unfold height at h
  omega

theorem displacement_height (j : Fin n) :
    height ((x j : ℚ) - a j) ≤ EncodingSize.rational (a j) + EncodingSize.integer (x j) := by
  have hi : height (x j : ℚ) ≤ EncodingSize.integer (x j) := by
    simp [height, EncodingSize.integer_eq]
  have := height_le_rat (a j)
  exact (Projection.height_sub _ _).trans (by omega)

theorem term_height (i j : Fin n) :
    height (C i j * ((x j : ℚ) - a j)) + 1 ≤
      EncodingSize.rational (C i j) + EncodingSize.rational (a j) + EncodingSize.integer (x j) := by
  have := displacement_height a x j
  have hm := Projection.height_mul (C i j) ((x j : ℚ) - a j)
  have hc := height_le_rat (C i j)
  omega

/-- Uniform over the order of summation of the entries of a row. -/
theorem partial_row_height (i : Fin n) (s : Finset (Fin n)) :
    height (∑ j ∈ s, C i j * ((x j : ℚ) - a j)) ≤ 1 + inputSize C a x := by
  have h := sum_height _ _ (term_height C a x i) s
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  have hi : EncodingSize.rationalVector (C i) ≤ rational_matrix_encoding_size C :=
    Finset.single_le_sum (f := fun j ↦ EncodingSize.rationalVector (C j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact h.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hi _) _) _)

theorem partial_row_size (i : Fin n) (s : Finset (Fin n)) :
    EncodingSize.rational (∑ j ∈ s, C i j * ((x j : ℚ) - a j)) ≤
      3 + 2 * inputSize C a x := by
  have := size_of_height (partial_row_height C a x i s)
  omega

theorem square_height (i : Fin n) :
    height (row C a x i ^ 2) + 1 ≤ 3 + 2 * inputSize C a x := by
  have h : height (row C a x i) ≤ 1 + inputSize C a x :=
    partial_row_height C a x i Finset.univ
  rw [sq]
  have := Projection.height_mul (row C a x i) (row C a x i)
  omega

/-- The same bound holds for any partial sum of squares, including the final energy. -/
theorem partial_energy_size (s : Finset (Fin n)) :
    EncodingSize.rational (∑ i ∈ s, row C a x i ^ 2) ≤
      3 + 2 * (n * (3 + 2 * inputSize C a x)) := by
  have h := size_of_height (sum_height _ _ (square_height C a x) s)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

theorem energy_size :
    EncodingSize.rational (energy C a x) ≤ 3 + 2 * (n * (3 + 2 * inputSize C a x)) :=
  partial_energy_size C a x Finset.univ

end FlatnessBits.PointTest
