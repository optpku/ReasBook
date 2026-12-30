/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionSlack

namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem two : 2 ≤ cap A b := by
  have := (dims A b).2
  linarith [show (0:ℝ) ≤ n by positivity]

theorem rise (i j : ℕ) (h : i ≤ j) : cap A b ^ i ≤ cap A b ^ j :=
  pow_le_pow_right₀ (by linarith [two A b]) h

theorem body (hc : IsCompact (rational_matrix_polyhedron A b))
    (B : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    let R := A.map (Rat.castHom ℝ)
    let d := fun i => (b i : ℝ)
    let s := d - R *ᵥ c
    (∀ i, euclideanNorm ((R * B) i) ≤ s i) →
    (∀ j, |c j| ≤ cap A b) ∧ (∀ j k, |(1 - shrink n) * B j k| ≤ cap A b ^ 2) ∧
    (∀ i, |s i| ≤ cap A b ^ 3) := by
  intro R d s hu
  have h0 (i) : 0 ≤ s i := (euclideanNorm_nonneg _).trans (hu i)
  have hp : c ∈ rational_matrix_polyhedron A b := by
    rw [mem_rational_matrix_polyhedron]
    exact sub_nonneg.mp (show 0 ≤ s from h0)
  have hq := point A b hc c hp
  have hK := two A b
  have hK' : 0 ≤ cap A b := by linarith
  refine ⟨hq,?_,?_⟩
  · intro j k
    let x := fun l => B l k
    have hx : c + x ∈ rational_matrix_polyhedron A b := by
      rw [mem_rational_matrix_polyhedron,Matrix.mulVec_add,add_comm,← le_sub_iff_add_le]
      intro i
      exact (le_abs_self _).trans ((coord ((R * B) i) k).trans (hu i))
    have hxj := point A b hc _ hx j
    rw [Pi.add_apply] at hxj
    unfold x at hxj
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (scale_bound n)).trans
    apply abs_le.mpr
    constructor <;> nlinarith [(abs_le.mp hxj).1,(abs_le.mp hxj).2,
      (abs_le.mp (hq j)).1,(abs_le.mp (hq j)).2]
  · intro i
    have ha : |(R *ᵥ c) i| ≤ (n : ℝ) * cap A b ^ 2 := by
      change |∑ j, R i j * c j| ≤ _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _ : Fin n, cap A b ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul,sq]
          exact mul_le_mul ((inputs A b).1 i j) (hq j) (abs_nonneg _) hK'
        _ = _ := by simp
    calc
      _ ≤ |d i| + |(R *ᵥ c) i| := abs_sub _ _
      _ ≤ cap A b + (n:ℝ) * cap A b ^ 2 := add_le_add ((inputs A b).2 i) ha
      _ ≤ (n + 2 : ℝ) * cap A b ^ 2 := by nlinarith
      _ ≤ cap A b * cap A b ^ 2 := by gcongr; exact (dims A b).2
      _ = _ := by ring

end FlatnessBits.Precision
