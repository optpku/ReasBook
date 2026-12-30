/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_NormalForm
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_PairSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_RestoreSize

/-! Output bit lengths of the integer substitution in (9.9). The product
estimate charges one additive term per recursion layer, not a factor of the
dimension at every layer. No time bound on the computation is inferred. -/
namespace FlatnessBits.NormalForm

open EncodingSize
variable {n p q : ℕ}

def transformBound (n s : ℕ) : ℕ := (n + 1) * (s + n + 2)

theorem gcd_size (d : Fin (n + 1) → ℤ) :
    EncodingSize.integer (coefficientGcd d) ≤ integerVector d := by
  by_cases h : ∃ i, d i ≠ 0
  · obtain ⟨i,hi⟩ := h
    have he := Nat.size_le_size (Int.natAbs_le_of_dvd_ne_zero (coefficientGcd_dvd d i) hi)
    exact (Nat.add_le_add he le_rfl).trans (RestoreSize.entry_size d i)
  · push Not at h
    have he : coefficientGcd d = 0 := Finset.gcd_eq_zero_iff.mpr (fun i _ ↦ h i)
    rw [he, show EncodingSize.integer 0 = 1 by rfl]
    exact le_trans (by omega : 1 ≤ n + 1) (RestoreSize.dimension_le d)

theorem product_entry_size (A B : Matrix (Fin n) (Fin n) ℤ)
    (ha : ∀ i j, EncodingSize.integer (A i j) ≤ p)
    (hb : ∀ i j, EncodingSize.integer (B i j) ≤ q) (i j : Fin n) :
    EncodingSize.integer ((A * B) i j) ≤ p + q + n + 1 := by
  have h (k : Fin n) : (A i k * B k j).natAbs ≤ 2 ^ (p + q) := by
    have ht := (RestoreSize.integer_mul (A i k) (B k j)).trans (Nat.add_le_add (ha i k) (hb k j))
    rw [integer_eq] at ht
    exact (Nat.size_le.mp (show (A i k * B k j).natAbs.size ≤ p + q by omega)).le
  rw [integer_eq,Matrix.mul_apply,Nat.add_le_add_iff_right,Nat.size_le,pow_add (2 : ℕ) (p + q) n]
  calc
    _ ≤ ∑ k, (A i k * B k j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _ : Fin n, 2 ^ (p + q) := Finset.sum_le_sum fun k _ ↦ h k
    _ = 2 ^ (p + q) * n := by simp [mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)

private theorem tail_length (B : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, EncodingSize.integer (B i j) ≤ p) (hp : 2 ≤ p)
    (i j : Fin (n + 1)) : EncodingSize.integer (liftTailMatrix B i j) ≤ p := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [liftTailMatrix, Fin.cons_zero, Fin.cons_succ] <;>
    first | exact h _ _ | exact hp | exact le_trans (by decide : EncodingSize.integer 0 ≤ 2) hp

private theorem head_length (B : Matrix (Fin 2) (Fin 2) ℤ)
    (h : ∀ i j, EncodingSize.integer (B i j) ≤ p) (hp : 2 ≤ p)
    (i j : Fin (n + 2)) : EncodingSize.integer (liftHeadMatrix B i j) ≤ p := by
  have aux (i : Fin (n + 2)) : i = 0 ∨ i = 1 ∨ ∃ k : Fin n, i = k.succ.succ := by
    cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => exact .inr (.inl rfl)
      | succ k => exact .inr (.inr ⟨k,rfl⟩)
  rcases aux i with rfl|rfl|⟨k,rfl⟩ <;>
    rcases aux j with rfl|rfl|⟨t,rfl⟩ <;>
    simp only [liftHeadMatrix, Fin.cons_one, Fin.cons_zero, Fin.cons_succ] <;>
    first
    | exact h _ _
    | exact le_trans (by decide : EncodingSize.integer 0 ≤ 2) hp
    | split <;> first | exact hp | exact le_trans (by decide : EncodingSize.integer 0 ≤ 2) hp

theorem transform_size
    (d : Fin n → ℤ) (i j : Fin n) :
    EncodingSize.integer (transform d i j) ≤ transformBound n (integerVector d) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      simp only [transform,transformBound]
      split <;> norm_num <;> omega
    | succ n =>
      let ds := Fin.tail d
      let s := integerVector d
      let t := integerVector ds
      have he : s = EncodingSize.integer (d 0) + t := by
        unfold s integerVector
        rw [Fin.sum_univ_succ]
        rfl
      have hg : EncodingSize.integer (coefficientGcd ds) ≤ t := gcd_size ds
      have hh (u v : Fin 2) : EncodingSize.integer (pair (d 0) (coefficientGcd ds) u v)
          ≤ s := by
        exact (pair_size_linear _ _ _ _).trans (by omega)
      have ht : 2 ≤ transformBound (n + 1) t := by
        unfold transformBound
        nlinarith
      have hq : 2 ≤ s := (show 2 ≤ n + 2 by omega).trans (RestoreSize.dimension_le d)
      rw [transform]
      refine (product_entry_size _ _ (tail_length _ (ih ds) ht) (head_length _ hh hq) i j).trans ?_
      have hs : transformBound (n + 1) t ≤ transformBound (n + 1) s := by
        unfold transformBound
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add
          (show t ≤ s by omega) le_rfl) le_rfl)
      change transformBound (n + 1) t + s + (n + 2) + 1 ≤ transformBound (n + 2) s
      apply le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hs le_rfl) le_rfl) le_rfl)
      unfold transformBound
      nlinarith

theorem transform_total (d : Fin n → ℤ) :
    RestoreSize.matrixSize (transform d) ≤ n * (n * transformBound n (integerVector d)) := by
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, transformBound n (integerVector d) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ transform_size d i j
    _ = _ := by simp

end FlatnessBits.NormalForm
