/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_RestoreSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Substitution

/-! Size of the reduced system in (9.9), for arbitrary integer substitution
data. We estimate the numerator and denominator simultaneously to avoid
doubling an accumulated length bound at each rational addition. -/
open scoped Matrix

namespace FlatnessBits.ReducedSize

variable {m n k : ℕ}

def height (q : ℚ) : ℕ := max q.num.natAbs.size q.den.size

private theorem div_height (u v : ℤ) (hv : v ≠ 0) {t : ℕ}
    (hu' : u.natAbs.size ≤ t) (hv' : v.natAbs.size ≤ t) :
    height (Rat.divInt u v) ≤ t := by
  have hd : (Rat.divInt u v).den ≤ v.natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd u v) hv
  have hn : (Rat.divInt u v).num.natAbs ≤ u.natAbs := by
    by_cases hu : u = 0
    · rw [(Rat.divInt_eq_zero hv).mpr hu, hu]
      simp
    exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd u hv) hu
  exact max_le ((Nat.size_le_size hn).trans hu') ((Nat.size_le_size hd).trans hv')

private theorem mul_bits (x y : ℕ) : (x*y).size ≤ x.size + y.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)

private theorem add_bits (x y : ℤ) {t : ℕ}
    (hx : x.natAbs.size ≤ t) (hy : y.natAbs.size ≤ t) :
    (x+y).natAbs.size ≤ t+1 := by
  rw [Nat.size_le, pow_succ, Nat.mul_two]
  exact (Int.natAbs_add_le _ _).trans_lt
    (Nat.add_lt_add (Nat.size_le.mp hx) (Nat.size_le.mp hy))

theorem height_add (x y : ℚ) : height (x+y) ≤ height x + height y + 1 := by
  have hx : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hy : (y.den : ℤ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  have eq : x+y = Rat.divInt (x.num * y.den + y.num * x.den) (x.den * (y.den : ℤ)) := by
    rw [← Rat.divInt_add_divInt _ _ hx hy, Rat.num_divInt_den, Rat.num_divInt_den]
  rw [eq]
  apply div_height _ _ (mul_ne_zero hx hy)
  · apply add_bits
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact (mul_bits _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_right _ _))
    · rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.add_comm (height x)]
      exact (mul_bits _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_right _ _))
  · rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (mul_bits _ _).trans (Nat.le_succ_of_le
      (Nat.add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem height_mul_int (x : ℚ) (z : ℤ) :
    height (x * z) + 1 ≤ EncodingSize.rational x + EncodingSize.integer z := by
  have hx : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have eq : x * z = Rat.divInt (x.num * z) x.den := by
    calc
      _ = Rat.divInt x.num x.den * Rat.divInt z 1 := by rw [Rat.num_divInt_den, Rat.intCast_eq_divInt]
      _ = _ := by rw [Rat.divInt_mul_divInt, mul_one]
  have h : height (x * z) ≤ height x + z.natAbs.size := by
    rw [eq]
    apply div_height _ _ hx
    · rw [Int.natAbs_mul]
      exact (mul_bits _ _).trans (Nat.add_le_add_right (le_max_left _ _) _)
    · rw [Int.natAbs_natCast]
      exact (le_max_right _ _).trans (Nat.le_add_right _ _)
  rw [EncodingSize.rational_eq, EncodingSize.integer_eq]
  unfold height at h ⊢
  omega

theorem partial_height (a : Fin k → ℚ) (z : Fin k → ℤ) (s : Finset (Fin k)) :
    height (∑ j ∈ s, a j * z j) ≤
      1 + ∑ j ∈ s, (EncodingSize.rational (a j) + EncodingSize.integer (z j)) := by
  induction s using Finset.induction_on with
  | empty => simp [height]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h := height_mul_int (a i) (z i)
    exact (height_add _ _).trans (by omega)

theorem dot_size (a : Fin k → ℚ) (z : Fin k → ℤ) :
    EncodingSize.rational (∑ j, a j * z j) ≤
      3 + 2 * (EncodingSize.rationalVector a + EncodingSize.integerVector z) := by
  have h := partial_height a z Finset.univ
  rw [Finset.sum_add_distrib] at h
  unfold height at h
  rw [EncodingSize.rational_eq, EncodingSize.rationalVector_eq_sum, EncodingSize.integerVector_eq_sum]
  omega

variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
  (D : Matrix (Fin (n + 1)) (Fin n) ℤ) (x₀ : Fin (n + 1) → ℤ)

def inputSize : ℕ := rational_linear_system_encoding_size A b +
  RestoreSize.matrixSize D + EncodingSize.integerVector x₀

theorem column_size (j : Fin n) :
    EncodingSize.integerVector (fun i ↦ D i j) ≤ RestoreSize.matrixSize D :=
  Finset.sum_le_sum fun i _ ↦ RestoreSize.entry_size (D i) j

theorem entry_size (i : Fin m) (j : Fin n) :
    EncodingSize.rational ((A * D.map (Int.castRingHom ℚ)) i j) ≤
      4 * inputSize A b D x₀ + 8 := by
  have hi : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
    Finset.single_le_sum (f := fun t ↦ EncodingSize.rationalVector (A t))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have := column_size D j
  rw [Matrix.mul_apply]
  unfold inputSize rational_linear_system_encoding_size
  exact (dot_size (A i) (fun r ↦ D r j)).trans (by omega)

theorem rhs_size (i : Fin m) :
    EncodingSize.rational (b i - (A *ᵥ fun j ↦ (x₀ j : ℚ)) i) ≤
      4 * inputSize A b D x₀ + 8 := by
  have hi : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
    Finset.single_le_sum (f := fun t ↦ EncodingSize.rationalVector (A t))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hb : EncodingSize.rational (b i) ≤ EncodingSize.rationalVector b :=
    Finset.single_le_sum (f := fun t ↦ EncodingSize.rational (b t))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hd := dot_size (A i) x₀
  have h := BranchSearch.substituted_rhs_size (∑ j, A i j * x₀ j) (b i) 1
  rw [Int.cast_one, mul_one, show EncodingSize.integer 1 = 2 by rfl] at h
  unfold inputSize rational_linear_system_encoding_size
  exact h.trans (by omega)

theorem reduced_size_rows :
    rational_linear_system_encoding_size (A * D.map (Int.castRingHom ℚ))
      (fun i ↦ b i - (A *ᵥ fun j ↦ (x₀ j : ℚ)) i) ≤
      m * (n + 1) * (4 * inputSize A b D x₀ + 8) := by
  let t := 4 * inputSize A b D x₀ + 8
  unfold rational_linear_system_encoding_size rational_matrix_encoding_size
    EncodingSize.rationalVector
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _i : Fin m, ((∑ _j : Fin n, t) + t) :=
      Finset.sum_le_sum fun i _ ↦ Nat.add_le_add
        (Finset.sum_le_sum fun j _ ↦ entry_size A b D x₀ i j) (rhs_size A b D x₀ i)
    _ = _ := by simp [t]; ring

theorem reduced_size :
    rational_linear_system_encoding_size (A * D.map (Int.castRingHom ℚ))
      (fun i ↦ b i - (A *ᵥ fun j ↦ (x₀ j : ℚ)) i) ≤
      4 * (inputSize A b D x₀)^2 + 8 * inputSize A b D x₀ := by
  have h : m * (n + 1) ≤ rational_matrix_encoding_size A := by
    calc
      _ = ∑ _i : Fin m, (n + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ vector_size_ge (A i)
  have ht : m * (n + 1) ≤ inputSize A b D x₀ := by
    unfold inputSize rational_linear_system_encoding_size
    omega
  refine (reduced_size_rows A b D x₀).trans ?_
  exact (Nat.mul_le_mul_right (4 * inputSize A b D x₀ + 8) ht).trans_eq (by ring)

end FlatnessBits.ReducedSize
