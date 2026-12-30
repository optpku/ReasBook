/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallSpace

namespace FlatnessBits.BallSpace
open Columns FlatnessSupport BallGain Precision BallBox BallCut
open scoped Matrix
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
open BallObjective

theorem strict (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (hx : Preserved A b X x) (D : Shape n) (a : Fin n → ℚ) (hd : Lower D)
    (hbad : ¬ FrameRounding.Valid A b (system D⁻¹ a)) :
    score (answer A b D a) X x <
    score (answer A b D a) (D.map (Rat.castHom ℝ)) (fun j => (a j : ℝ)) := by
  obtain ⟨hl,hp,hf,he,_⟩ := hx
  unfold answer
  cases h : result A b D a with
  | some p =>
    obtain ⟨i,hi,rfl⟩ := selected A b D a h
    exact (retained A b D a i X x hf).trans_lt (excluded A b D a i hi)
  | none =>
    apply lt_of_lt_of_le _ (value D a).ge
    apply points D hd X x hl hp
    by_contra! hle
    apply hbad
    apply BallGain.valid A b D a h
    intro F f hF
    have h0 : 0 ≤ X.det := by
      rw [Matrix.det_of_lowerTriangular X (fun i j hij => hl i j hij)]
      exact Finset.prod_nonneg (fun i _ => (hp i).le)
    apply (he F f hF).trans_le
    rw [abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right hle (by unfold gain; linarith [(small n).1])

def pass (z : Space n ℚ) := FrameRounding.Valid A b (system (mat z)⁻¹ (vec z))
def normalAt (z : Space n ℚ) := coeff (answer A b (mat z) (vec z))

theorem separates (u : Space n ℝ) (hu : Preserved A b (mat u) (vec u))
    (z : Space n ℚ) (hz : ¬ pass A b z) :
    (fun i => (normalAt A b z i : ℝ)) ⬝ᵥ u <
      (fun i => (normalAt A b z i : ℝ)) ⬝ᵥ (fun i => (z i : ℝ)) := by
  have he : mat (fun i => (z i : ℝ)) = (mat z).map (Rat.castHom ℝ) := by
    ext i j
    by_cases h : i < j <;> simp [mat,h]
  unfold normalAt
  rw [evaluate,evaluate,he]
  exact strict A b _ _ hu (mat z) (vec z) (triangular z) hz

end FlatnessBits.BallSpace
