/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallSpaceStrict

namespace FlatnessBits.BallSpace
open Columns FlatnessSupport BallGain Precision BallBox BallCut
open scoped Matrix
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
open BallObjective

theorem outer (hc : IsCompact (rational_matrix_polyhedron A b))
    (B : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (h : directAffineEuclideanBall B c ⊆ rational_matrix_polyhedron A b) :
    ∀ i, |pack B c i| ≤ 2 * cap A b := by
  have hu := (feasible_iff A b B c).mp h
  have hq := (body A b hc B c hu).1
  rintro ⟨j,_|k⟩
  · change |c j| ≤ _
    linarith [hq j,two A b]
  · let x := fun l => B l k
    have hx : c + x ∈ rational_matrix_polyhedron A b := by
      rw [mem_rational_matrix_polyhedron,Matrix.mulVec_add,add_comm,← le_sub_iff_add_le]
      intro i
      exact (le_abs_self _).trans ((coord ((A.map (Rat.castHom ℝ) * B) i) k).trans (hu i))
    have hp := point A b hc _ hx j
    change |c j + B j k| ≤ _ at hp
    change |B j k| ≤ _
    rw [← add_sub_cancel_left (c j) (B j k)]
    exact (abs_sub _ _).trans (by linarith [hq j])

theorem region (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ w : Space n ℝ, (∀ i, |w i| ≤ 2 * cap A b) ∧
      ∀ u : Space n ℝ, (∀ i, |u i - w i| ≤ width A b) →
      Preserved A b (mat u) (vec u) := by
  obtain ⟨B,c,hl,h⟩ := interior_box A b hi hc
  have hw : 0 ≤ width A b := by rw [width_eq]; positivity
  have hb : Preserved A b B c := by
    simpa using h 0 0 (by intro i j _; simp) (by simpa using fun (_ _ : Fin n) => hw)
      (by simpa using fun (_ : Fin n) => hw)
  refine ⟨pack B c,outer A b hc B c hb.2.2.1,?_⟩
  intro u hu
  let e := u - pack B c
  obtain ⟨hm,hv⟩ := spread e hw hu
  obtain ⟨h1,h2⟩ := unpack B c hl e
  have he : pack B c + e = u := add_sub_cancel _ _
  rw [he] at h1 h2
  rw [h1,h2]
  exact h _ _ (triangular e) hm hv

end FlatnessBits.BallSpace
