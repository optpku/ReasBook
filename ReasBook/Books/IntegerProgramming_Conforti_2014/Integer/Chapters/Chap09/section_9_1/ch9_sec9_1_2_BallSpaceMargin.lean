/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallSpaceBounds

/-! Uniform margin in the unprojected space. Even a query on the
boundary of the common box must already give an admissible rounding. -/
namespace FlatnessBits.BallSpace
open Columns FlatnessSupport BallGain Precision BallBox BallCut
open scoped Matrix
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
open BallObjective

noncomputable def dual (z : Space n ℚ) : Space n ℝ := fun i => (normalAt A b z i : ℝ)

theorem margin (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ w : Space n ℝ, (∀ i, |w i| ≤ 2 * cap A b) ∧
    ∀ z : Space n ℚ, ¬ pass A b z →
      dual A b z ⬝ᵥ w + width A b * ∑ i, |dual A b z i| <
        dual A b z ⬝ᵥ (fun i => (z i : ℝ)) := by
  obtain ⟨w,hb,h⟩ := region A b hi hc
  refine ⟨w,hb,?_⟩
  intro z hz
  let d := dual A b z
  let v : Space n ℝ := fun i => if 0 ≤ d i then width A b else -width A b
  have hw : 0 ≤ width A b := by rw [width_eq]; positivity
  have hv (i) : |(w + v) i - w i| ≤ width A b := by
    simp only [Pi.add_apply,add_sub_cancel_left,v]
    split <;> simp [abs_of_nonneg hw]
  have he : d ⬝ᵥ v = width A b * ∑ i, |d i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi' : 0 ≤ d i
    · simp [v,hi',abs_of_nonneg hi',mul_comm]
    · simp [v,hi',abs_of_neg (lt_of_not_ge hi'),mul_comm]
  have hs : d ⬝ᵥ (w + v) < d ⬝ᵥ (fun i => (z i : ℝ)) := separates A b _ (h _ hv) z hz
  rw [dotProduct_add,he] at hs
  exact hs

theorem nonzero (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (z : Space n ℚ) (hz : ¬ pass A b z) : normalAt A b z ≠ 0 := by
  obtain ⟨w,_,h⟩ := margin A b hi hc
  intro h0
  have he : dual A b z = 0 := by ext; simp [dual,h0]
  simpa [he] using h z hz

end FlatnessBits.BallSpace
