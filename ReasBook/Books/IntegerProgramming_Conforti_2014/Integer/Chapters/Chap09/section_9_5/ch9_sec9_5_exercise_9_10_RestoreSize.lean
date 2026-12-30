/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10

/-! Bit lengths for the affine reconstruction (9.9). All matrix and vector
entries include their sign. A subset of columns covers the intermediate sums
of any accumulation order without repeated columns. These bounds concern
representation size and do not assume a unit cost for integer arithmetic. -/

namespace FlatnessBits.RestoreSize

open EncodingSize

variable {n k : ℕ}

def matrixSize (D : Matrix (Fin n) (Fin k) ℤ) : ℕ :=
  ∑ i, integerVector (D i)

def inputSize (D : Matrix (Fin n) (Fin k) ℤ) (x₀ : Fin n → ℤ) (y : Fin k → ℤ) : ℕ :=
  matrixSize D + integerVector x₀ + integerVector y

theorem integer_mul (x y : ℤ) :
    EncodingSize.integer (x*y) ≤ EncodingSize.integer x + EncodingSize.integer y := by
  have h : (x*y).natAbs.size ≤ x.natAbs.size + y.natAbs.size := by
    rw [Nat.size_le, Int.natAbs_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)
  simp only [integer_eq]
  omega

theorem integer_add (x y : ℤ) :
    EncodingSize.integer (x+y) ≤ EncodingSize.integer x + EncodingSize.integer y := by
  let s := x.natAbs.size + y.natAbs.size
  have hx : x.natAbs < 2^s := (Nat.lt_size_self _).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hy : y.natAbs < 2^s := (Nat.lt_size_self _).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have h : (x+y).natAbs.size ≤ s + 1 := by
    rw [Nat.size_le, pow_succ]
    exact (Int.natAbs_add_le x y).trans_lt (by omega)
  simp only [integer_eq]
  unfold s at h
  omega

theorem sum_size (z : ℤ) (v : Fin k → ℤ) (s : Finset (Fin k)) :
    EncodingSize.integer (z + ∑ j ∈ s, v j) ≤
      EncodingSize.integer z + ∑ j ∈ s, EncodingSize.integer (v j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (v i), ← add_assoc]
    exact (integer_add _ _).trans (by omega)

theorem entry_size (v : Fin k → ℤ) (j : Fin k) :
    EncodingSize.integer (v j) ≤ integerVector v :=
  Finset.single_le_sum (f := fun t ↦ EncodingSize.integer (v t))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

theorem dimension_le (v : Fin k → ℤ) : k ≤ integerVector v := by
  calc
    k = ∑ _ : Fin k, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by rw [integer_eq]; omega

variable (D : Matrix (Fin n) (Fin k) ℤ) (x₀ : Fin n → ℤ) (y : Fin k → ℤ)

theorem row_size (i : Fin n) : integerVector (D i) ≤ matrixSize D :=
  Finset.single_le_sum (f := fun t ↦ integerVector (D t))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

theorem product_size (i : Fin n) (j : Fin k) :
    EncodingSize.integer (D i j * y j) ≤ inputSize D x₀ y := by
  have he := (entry_size (D i) j).trans (row_size D i)
  have hy := entry_size y j
  unfold inputSize
  exact (integer_mul _ _).trans (by omega)

theorem products_total (i : Fin n) (s : Finset (Fin k)) :
    (∑ j ∈ s, EncodingSize.integer (D i j * y j)) ≤
      integerVector (D i) + integerVector y := by
  calc
    _ ≤ ∑ j ∈ s, (EncodingSize.integer (D i j) + EncodingSize.integer (y j)) :=
      Finset.sum_le_sum fun _ _ ↦ integer_mul _ _
    _ ≤ ∑ j, (EncodingSize.integer (D i j) + EncodingSize.integer (y j)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun _ _ _ ↦ Nat.zero_le _)
    _ = _ := by rw [Finset.sum_add_distrib]; rfl

theorem subtotal (i : Fin n) (s : Finset (Fin k)) :
    EncodingSize.integer (∑ j ∈ s, D i j * y j) ≤ inputSize D x₀ y := by
  have h := sum_size 0 (fun j ↦ D i j * y j) s
  rw [zero_add, show EncodingSize.integer 0 = 1 by rfl] at h
  have hx : 1 ≤ integerVector x₀ := (show 1 ≤ EncodingSize.integer (x₀ i) by
    rw [integer_eq]; omega).trans (entry_size x₀ i)
  have := products_total D y i s
  have := row_size D i
  unfold inputSize
  omega

theorem accumulator (i : Fin n) (s : Finset (Fin k)) :
    EncodingSize.integer (x₀ i + ∑ j ∈ s, D i j * y j) ≤ inputSize D x₀ y := by
  have h := sum_size (x₀ i) (fun j ↦ D i j * y j) s
  have := products_total D y i s
  have := row_size D i
  have := entry_size x₀ i
  unfold inputSize
  omega

theorem coordinate (i : Fin n) :
    EncodingSize.integer (restore D x₀ y i) ≤ inputSize D x₀ y :=
  accumulator D x₀ y i Finset.univ

theorem restore_size :
    integerVector (restore D x₀ y) ≤ (inputSize D x₀ y)^2 := by
  have hn : n ≤ inputSize D x₀ y := by
    unfold inputSize
    have := dimension_le x₀
    omega
  calc
    _ ≤ ∑ _i : Fin n, inputSize D x₀ y :=
      Finset.sum_le_sum fun i _ ↦ coordinate D x₀ y i
    _ = n * inputSize D x₀ y := by simp
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ hn

theorem vector_bits (v : Fin n → ℤ) :
    (vector v).length = 2 * integerVector v := by
  rw [vector, flat_length, integerVector, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [FlatnessBits.integer, List.length_cons, natural_length, integer_eq]
  omega

theorem witness_bits :
    (false :: vector (restore D x₀ y)).length ≤ 2 * (inputSize D x₀ y)^2 + 1 := by
  rw [List.length_cons, vector_bits]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (restore_size D x₀ y))

end FlatnessBits.RestoreSize
