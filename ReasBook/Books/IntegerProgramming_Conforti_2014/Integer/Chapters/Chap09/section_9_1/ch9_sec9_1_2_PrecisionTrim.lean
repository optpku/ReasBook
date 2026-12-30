/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionBody

namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}

theorem trim (R : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (s w : Fin m → ℝ) {K : ℝ} (hk : 1 ≤ K) (hn : (n : ℝ) ≤ K)
    (hw : ∀ i, 0 ≤ w i) (hm : mass s w = n) (he : residue (R * B) s w = 0)
    (hl : ∀ i, R i ≠ 0 → 1 ≤ K ^ 2 * s i) :
    ∃ z : Fin m → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, |z i| ≤ K ^ 5) ∧
      mass s z + (n + 1 : ℝ) * residue ((1 - shrink n) • (R * B)) s z < n + 1 / 2 := by
  classical
  let z := fun i => if R i = 0 then 0 else w i
  let V := (1 - shrink n) • (R * B)
  have h0 : 0 < K := by linarith
  have hz (i) : 0 ≤ z i ∧ z i ≤ w i := by
    unfold z
    split <;> simp [hw i]
  have hmass : mass s z ≤ mass s w :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i).2 (sq_nonneg _)
  have hf (j) : first V s z j = first V s w j := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : R i = 0
    · simp [V,Matrix.mul_apply,hi]
    · simp [z,hi]
  have hg (j k) : second V z j k = second V w j k := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : R i = 0
    · simp [V,Matrix.mul_apply,hi]
    · simp [z,hi]
  have hr : residue V s z = residue V s w := by simp only [residue,hf,hg]
  refine ⟨z,fun i => (hz i).1,?_,?_⟩
  · intro i
    rw [abs_of_nonneg (hz i).1]
    unfold z
    split
    · positivity
    next h =>
      have hi : w i * s i ^ 2 ≤ mass s w :=
        Finset.single_le_sum (f := fun j => w j * s j ^ 2)
          (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (Finset.mem_univ i)
      calc
        _ ≤ w i * (K ^ 2 * s i) ^ 2 := le_mul_of_one_le_right (hw i) (one_le_pow₀ (hl i h))
        _ = K ^ 4 * (w i * s i ^ 2) := by ring
        _ ≤ K ^ 4 * K := mul_le_mul_of_nonneg_left (hi.trans (hm.le.trans hn)) (by positivity)
        _ = _ := by ring
  · change mass s z + _ * residue V s z < _
    rw [hr]
    exact (add_le_add hmass le_rfl).trans_lt
      (contraction_margin (R * B) s w he hm).2.2.2

end FlatnessBits.Precision
