/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallGainTriangle

/-! Supporting plane for the determinant on triangular coordinates.
The logarithm is used only in the proof of the supporting inequality. -/
namespace FlatnessBits.BallObjective
open Columns FlatnessSupport BallGain BallCut
open scoped Matrix
variable {m n : ℕ}

theorem tangent (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h : (∏ i, x i) < ∏ i, y i) :
    ∑ i, (-1 / x i) * y i < ∑ i, (-1 / x i) * x i := by
  have hp : 0 < ∏ i, x i := Finset.prod_pos fun i _ => hx i
  have hl : 0 < Real.log (∏ i, y i / x i) := by
    rw [Finset.prod_div_distrib]
    exact Real.log_pos ((one_lt_div hp).mpr h)
  rw [Real.log_prod (fun i _ => (div_pos (hy i) (hx i)).ne')] at hl
  apply sub_pos.mp
  rw [← Finset.sum_sub_distrib]
  apply hl.trans_le
  apply Finset.sum_le_sum
  intro i _
  apply (Real.log_le_sub_one_of_pos (div_pos (hy i) (hx i))).trans
  have := (hx i).ne'
  apply le_of_eq
  field_simp
  ring

def slope (D : Shape n) (i : Fin n) : ℚ :=
  if ∀ j, 0 < D j j then -1 / pivot (D i i)
  else if D i i ≤ 0 then -1 else 0

def guide (D : Shape n) : Plane n :=
  (Matrix.diagonal (slope D),0,∑ i, slope D i * D i i)

theorem evaluate (D : Shape n) (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    score (guide D) X x = ∑ i, (slope D i : ℝ) * X i i := by
  simp [score,guide,Matrix.diagonal_apply,apply_ite Rat.cast,ite_mul]

theorem value (D : Shape n) (a : Fin n → ℚ) :
    score (guide D) (D.map (Rat.castHom ℝ)) (fun j => (a j : ℝ)) =
      ((guide D).2.2 : ℝ) := by
  rw [evaluate]
  simp [guide]

theorem boundary (D : Shape n) (X : Matrix (Fin n) (Fin n) ℝ)
    (hp : ∀ i, 0 < X i i) (h : ¬ ∀ i, 0 < D i i) :
    (∑ i, (slope D i : ℝ) * X i i) < ∑ i, (slope D i : ℝ) * (D i i : ℝ) := by
  have hg (i) (hi : D i i ≤ 0) : (slope D i : ℝ) * X i i <
      (slope D i : ℝ) * (D i i : ℝ) := by
    have hn : (D i i : ℝ) ≤ 0 := by exact_mod_cast hi
    simp only [slope,if_neg h,if_pos hi,Rat.cast_neg,Rat.cast_one]
    linarith [hp i]
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : D i i ≤ 0
    · exact (hg i hi).le
    · simp [slope,h,hi]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    exact ⟨i,Finset.mem_univ i,hg i (le_of_not_gt hi)⟩

theorem points (D : Shape n) (hd : Lower D)
    (X : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (hx : Lower X)
    (hp : ∀ i, 0 < X i i) (h : |(D.map (Rat.castHom ℝ)).det| < X.det) :
    score (guide D) X x < ((guide D).2.2 : ℝ) := by
  rw [← value D 0,evaluate,evaluate]
  by_cases ha : ∀ j, 0 < D j j
  · have ht : Lower (D.map (Rat.castHom ℝ)) := by
      intro i j hij
      simp [hd i j hij]
    have he := (le_abs_self _).trans_lt h
    rw [Matrix.det_of_lowerTriangular _ (fun i j hij => ht i j hij),
      Matrix.det_of_lowerTriangular _ (fun i j hij => hx i j hij)] at he
    have hs (i) : (slope D i : ℝ) = -1 / (D i i : ℝ) := by
      simp [slope,ha,pivot,not_le.mpr (ha i)]
    simp only [hs,Matrix.map_apply,Rat.coe_castHom]
    exact tangent _ _ (fun i => Rat.cast_pos.mpr (ha i)) hp he
  · exact boundary D X hp ha

end FlatnessBits.BallObjective
