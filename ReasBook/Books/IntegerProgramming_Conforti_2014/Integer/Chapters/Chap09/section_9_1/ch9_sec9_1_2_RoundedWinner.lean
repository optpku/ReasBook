/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedReplay

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
open BallSpace BallGain BallBox Columns FlatnessSupport
open Polynomial AxisCost
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def chosen := best A b (points A b (inputBits A b))

theorem choose_mem (xs : List (Space n ℚ)) (y : Space n ℚ) :
    xs.foldl (choose A b) y = y ∨ xs.foldl (choose A b) y ∈ xs := by
  induction xs generalizing y with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.mem_cons]
    rcases ih (choose A b y x) with h|h
    · rw [h]
      unfold choose
      split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    · exact Or.inr (Or.inr h)

theorem chosen_peak (hc : IsCompact (rational_matrix_polyhedron A b)) :
    AxisInner.size A b (mat (chosen A b)) (vec (chosen A b)) ≤
      peakPoly.eval (rational_linear_system_encoding_size A b) := by
  have hw := width_uniform A b hc
  have hn := DirectionCharge.dimension A b hc
  have ht : 2 ≤ pointWidth n (inputBits A b) := by unfold pointWidth width; omega
  have hx (i) : EncodingSize.rational (chosen A b i) ≤ pointWidth n (inputBits A b) := by
    rcases choose_mem A b (points A b (inputBits A b)) 0 with h|h
    · change chosen A b = 0 at h
      rw [h,Pi.zero_apply,show EncodingSize.rational 0 = 2 by decide]
      exact ht
    · exact point_length A b _ _ h i
  apply (one_packet A b ht hx).trans
  simp only [peakPoly,eval_mul,eval_add,eval_X]
  gcongr

theorem regular (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    IsUnit (mat (chosen A b)).det := by
  obtain ⟨z,hz,hw⟩ := wins_at A b hi hc _ (enough A b)
  have hv : Wins A b (chosen A b) :=
    transfer A b z _ hw (monotone A b _ _ _ (Or.inr hz))
  have h := hv.2 _ _ ((BallCut.safe_iff A b _ _).mp
    ((BallCut.all_safe A b (mat (chosen A b)) (vec (chosen A b))).mp hv.1))
  rw [isUnit_iff_ne_zero]
  intro he
  have hn : (realMat (mat (chosen A b))).det = 0 := by
    change ((Rat.castHom ℝ).mapMatrix (mat (chosen A b))).det = _
    rw [← RingHom.map_det,he,map_zero]
  change |(realMat (mat (chosen A b))).det| < |(realMat (mat (chosen A b))).det| * gain n at h
  rw [hn,abs_zero,zero_mul] at h
  exact (lt_irrefl _ h)

end FlatnessBits.Rounded
