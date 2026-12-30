/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Explicit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Recursive

/-! Exercise 9.10. Pass an actual bounded rational system to the compact-input
recursion. Corollary 4.37 ensures that a single witness survives truncation
whenever the original system is integer feasible. No list of box points is made.
The length estimates below concern data, not bit operations. -/
namespace FlatnessBits.BranchSearch.BoxReduction
open scoped Matrix

variable {m n p : ℕ}

def stack (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin p) (Fin n) ℚ) :
    Matrix (Fin (m + p)) (Fin n) ℚ := Matrix.of (Fin.append A B)

theorem stack_mem (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin p) (Fin n) ℚ)
    (b : Fin m → ℚ) (c : Fin p → ℚ) (x : Fin n → ℝ) :
    x ∈ rational_matrix_polyhedron (stack A B) (Fin.append b c) ↔
      x ∈ rational_matrix_polyhedron A b ∧ x ∈ rational_matrix_polyhedron B c := by
  simp only [mem_rational_matrix_polyhedron, Pi.le_def, Matrix.mulVec, stack, Matrix.map_apply,
    Matrix.of_apply]
  constructor
  · intro hx
    exact ⟨fun i ↦ by simpa only [Fin.append_left] using hx (Fin.castAdd p i),
      fun i ↦ by simpa only [Fin.append_right] using hx (Fin.natAdd m i)⟩
  · rintro ⟨ha,hb⟩ i
    induction i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using ha j
    | right j => simpa only [Fin.append_right] using hb j

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- Stack the rows of A, I, and -I in that order. -/
def matrix : Matrix (Fin (m + (n + n))) (Fin n) ℚ := stack A (stack 1 (-1))

def rhs (n : ℕ) (r : ℤ) : Fin (m + (n + n)) → ℚ :=
  Fin.append b (Fin.append (fun _ : Fin n ↦ (r : ℚ)) (fun _ : Fin n ↦ (r : ℚ)))

theorem represented (r : ℤ) :
    rational_matrix_polyhedron (matrix A) (rhs b n r) = bounded_rational_polyhedron A b r := by
  ext x
  rw [matrix, rhs, stack_mem, stack_mem, mem_bounded_rational_polyhedron_iff]
  apply and_congr_right
  intro _
  simp only [mem_rational_matrix_polyhedron, Pi.le_def, Matrix.mulVec, Matrix.map_apply,
    Matrix.neg_apply, Matrix.one_apply, dotProduct, Rat.cast_intCast]
  simp [apply_ite, neg_le, forall_and, and_comm]

theorem compact (r : ℤ) :
    IsCompact (rational_matrix_polyhedron (matrix A) (rhs b n r)) := by
  let lo : Fin n → ℝ := fun _ ↦ -(r : ℝ)
  let hi : Fin n → ℝ := fun _ ↦ (r : ℝ)
  apply (isCompact_Icc (a := lo) (b := hi)).of_isClosed_subset
  · exact isClosed_polyhedron_le_set_local _ _
  · rw [represented]
    intro x hx
    exact ⟨fun i ↦ (hx.2 i).1, fun i ↦ (hx.2 i).2⟩

theorem original (r : ℤ) :
    rational_matrix_polyhedron (matrix A) (rhs b n r) ⊆ rational_matrix_polyhedron A b := by
  rw [represented]
  exact fun _ hx ↦ hx.1

def exponent : ℕ := Explicit.blockBound (n + n + rational_linear_system_encoding_size A b)
def radius : ℤ := Int.ofNat (2 ^ exponent A b)
def boundedRhs := rhs b n (radius A b)

theorem feasible_iff :
    contains_integral_point (rational_matrix_polyhedron (matrix A) (boundedRhs A b)) ↔
      contains_integral_point (rational_matrix_polyhedron A b) := by
  constructor
  · exact contains_integral_point_mono (original A b _)
  · intro hf
    let s := rational_linear_system_encoding_size A b
    have hA (i : Fin m) (j : Fin n) : EncodingSize.rational (A i j) ≤ s := by
      have hr : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
        Finset.single_le_sum (f := fun i ↦ EncodingSize.rationalVector (A i))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact (length_entry (A i) j).trans (hr.trans (Nat.le_add_right _ _))
    have hb (i : Fin m) : EncodingSize.rational (b i) ≤ s :=
      (length_entry b i).trans (Nat.le_add_left _ _)
    obtain ⟨z, hz, hsize⟩ := Explicit.small_witness A b s hA hb hf
    rw [boundedRhs, represented]
    refine contains_integral_point_iff.mpr ⟨z, hz, ?_⟩
    intro i
    have hi : (z i).natAbs ≤ 2 ^ exponent A b :=
      (natAbs_lt_twoPow_of_integerVectorEncoding_le hsize i).le
    have hzi : |z i| ≤ radius A b := by
      simpa only [radius, Int.ofNat_eq_natCast, Int.natCast_natAbs] using Int.ofNat_le.mpr hi
    apply abs_le.mp
    simp only [Function.comp_apply]
    exact_mod_cast hzi

def solve (s : Strategy) := recursive s (matrix A) (boundedRhs A b)

/-- The only hypothesis on the solver is admissibility on compact systems.
There is no restriction on the input system, even for empty or unbounded sets. -/
theorem solve_spec {s : Strategy} (hs : Admissible s) :
    (∀ z, solve A b s = some z → Int.cast ∘ z ∈ rational_matrix_polyhedron A b) ∧
    (solve A b s = none ↔ ¬ contains_integral_point (rational_matrix_polyhedron A b)) := by
  have hr := recursive_spec hs (matrix A) (boundedRhs A b) (compact A b _)
  exact ⟨fun z hz ↦ original A b _ (hr.1 z hz), hr.2.trans (not_congr (feasible_iff A b))⟩


theorem stack_size (B : Matrix (Fin p) (Fin n) ℚ) (c : Fin p → ℚ) :
    rational_linear_system_encoding_size (stack A B) (Fin.append b c) =
      rational_linear_system_encoding_size A b + rational_linear_system_encoding_size B c := by
  unfold rational_linear_system_encoding_size rational_matrix_encoding_size
  rw [Fin.sum_univ_add]
  rw [EncodingSize.rationalVector_eq_sum (Fin.append b c), Fin.sum_univ_add]
  simp only [stack, Matrix.of_apply, Fin.append_left, Fin.append_right, EncodingSize.rationalVector_eq_sum]
  omega

theorem radius_size : EncodingSize.rational (radius A b : ℚ) = exponent A b + 3 := by
  simp [radius, EncodingSize.rational_eq, Nat.size_pow, Nat.add_assoc]

private theorem box_rows_size (B : Matrix (Fin n) (Fin n) ℚ)
    (h : ∀ i j, EncodingSize.rational (B i j) ≤ 3) :
    rational_linear_system_encoding_size B (fun _ ↦ (radius A b : ℚ)) ≤
      n * (n * 3 + (exponent A b + 3)) := by
  unfold rational_linear_system_encoding_size rational_matrix_encoding_size EncodingSize.rationalVector
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _i : Fin n, (n * 3 + (exponent A b + 3)) := by
      refine Finset.sum_le_sum fun i _ ↦ Nat.add_le_add ?_ (radius_size A b).le
      simpa using (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦ h i j)
    _ = _ := by simp

/-- The new rows have constant-size coefficients and a shared RHS whose
encoding length is explicitly bounded in terms of the original input size. -/
theorem augmented_size :
    rational_linear_system_encoding_size (matrix A) (boundedRhs A b) ≤
      rational_linear_system_encoding_size A b +
      2 * n * (n * 3 + (Explicit.coefficient *
        (n + rational_linear_system_encoding_size A b + 1)^17 + 3)) := by
  rw [matrix, boundedRhs, rhs, stack_size, stack_size]
  have hI : ∀ i j : Fin n, EncodingSize.rational ((1 : Matrix _ _ ℚ) i j) ≤ 3 := by
    intro i j
    rw [Matrix.one_apply]
    split <;> norm_num [EncodingSize.rational_eq]
  have hN : ∀ i j : Fin n, EncodingSize.rational ((-1 : Matrix _ _ ℚ) i j) ≤ 3 := by
    intro i j
    simpa [EncodingSize.rational_eq] using hI i j
  apply Nat.add_le_add_left
  have he : exponent A b ≤ Explicit.coefficient *
      (n + rational_linear_system_encoding_size A b + 1)^17 := Explicit.majorant n _
  refine (Nat.add_le_add (box_rows_size A b _ hI) (box_rows_size A b _ hN)).trans ?_
  rw [← two_mul, ← mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end FlatnessBits.BranchSearch.BoxReduction
