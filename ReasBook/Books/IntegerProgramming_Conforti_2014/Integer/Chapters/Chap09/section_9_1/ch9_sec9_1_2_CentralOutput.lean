/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralBack

namespace FlatnessBits.Central
open scoped Matrix
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

open Precision

theorem selected (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) (l : ℕ) (hl : bits A b ≤ l) :
    Wins A b (best A b (queries A b l)) := by
  obtain ⟨z,hz,hw⟩ := hit A b hi hc l hl
  exact transfer A b z _ hw (monotone A b _ _ _ (Or.inr hz))

def encode (z : Space n ℚ) := system (solve (mat z) n) (vec z)

theorem output (z : Space n ℚ) (hz : Wins A b z) : FrameRounding.Valid A b (encode z) := by
  have hd : IsUnit (mat z).det := by
    have h := hz.2 _ _ ((BallCut.safe_iff A b _ _).mp
      ((BallCut.all_safe A b (mat z) (vec z)).mp hz.1))
    rw [isUnit_iff_ne_zero]
    intro he
    have hn : (realMat (mat z)).det = 0 := by
      change ((Rat.castHom ℝ).mapMatrix (mat z)).det = _
      rw [← RingHom.map_det,he,map_zero]
    change |(realMat (mat z)).det| < |(realMat (mat z)).det| * gain n at h
    rw [hn,abs_zero,zero_mul] at h
    exact (lt_irrefl _ h)
  rw [encode,inverse _ (triangular z) hd]
  exact BallGain.valid _ _ _ _ hz.1 hz.2

def run (l : ℕ) := encode (best A b (queries A b l))

theorem valid (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) (l : ℕ) (hl : bits A b ≤ l) :
    FrameRounding.Valid A b (run A b l) :=
  output A b _ (selected A b hi hc l hl)

end FlatnessBits.Central
