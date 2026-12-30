/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralQueries

namespace FlatnessBits.Central
open scoped Matrix
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def merit (z : Space n ℚ) : ℚ :=
  if feasible A b z then |∏ i, mat z i i| else -1

def choose (u v : Space n ℚ) :=
  if merit A b u ≤ merit A b v then v else u

def best (xs : List (Space n ℚ)) := xs.foldl (choose A b) 0

theorem monotone (xs : List (Space n ℚ)) (y z : Space n ℚ)
    (h : y = z ∨ z ∈ xs) : merit A b z ≤ merit A b (xs.foldl (choose A b) y) := by
  induction xs generalizing y z with
  | nil =>
    have he : y = z := h.resolve_right (List.not_mem_nil)
    simp [he]
  | cons x xs ih =>
    rw [List.foldl_cons]
    by_cases he : z ∈ xs
    · exact ih _ _ (Or.inr he)
    have hu := ih (choose A b y x) (choose A b y x) (Or.inl rfl)
    apply le_trans _ hu
    rcases h with h|h
    · subst y
      unfold choose
      split
      · assumption
      · exact le_rfl
    · have h' := (List.mem_cons.mp h).resolve_right he
      subst x
      unfold choose
      split
      · exact le_rfl
      · exact le_of_not_ge (by assumption)

theorem worth (z : Space n ℚ) (hz : feasible A b z) :
    (merit A b z : ℝ) = |(realMat (mat z)).det| := by
  have hd : (mat z).det = ∏ i, mat z i i :=
    Matrix.det_of_lowerTriangular _ (fun i j h => triangular z i j h)
  rw [merit,if_pos hz,← hd,Rat.cast_abs]
  exact congrArg abs ((Rat.castHom ℝ).map_det (mat z))

theorem transfer (u v : Space n ℚ) (hu : Wins A b u) (he : merit A b u ≤ merit A b v) :
    Wins A b v := by
  have hv : feasible A b v := by
    by_contra hn
    rw [merit,if_pos hu.1,merit,if_neg hn] at he
    exact (not_le_of_gt (lt_of_lt_of_le (by norm_num : (-1 : ℚ) < 0) (abs_nonneg _))) he
  refine ⟨hv,?_⟩
  intro F f h
  apply (hu.2 F f h).trans_le
  apply mul_le_mul_of_nonneg_right _ (by unfold gain; linarith [(small n).1])
  rw [← worth A b u hu.1,← worth A b v hv]
  exact_mod_cast he

end FlatnessBits.Central
