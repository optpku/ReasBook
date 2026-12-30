/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralChoose

namespace FlatnessBits.Central
open scoped Matrix
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- Forward substitution with all columns of the identity at once. -/
def solve (D : Shape n) : ℕ → Shape n
  | 0 => 0
  | k + 1 =>
    let X := solve D k
    Matrix.of fun i j => ((1 : Shape n) i j -
      ∑ l ∈ Finset.univ.erase i, D i l * X l j) / D i i

theorem exact_rows (D : Shape n) (hl : Lower D) (hd : IsUnit D.det) (k : ℕ)
    (i j : Fin n) (hi : i.val < k) : solve D k i j = D⁻¹ i j := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have hn : D i i ≠ 0 := by
      have he : D.det = ∏ j, D j j := Matrix.det_of_lowerTriangular _ (fun a b h => hl a b h)
      intro h
      exact hd.ne_zero (he.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))
    have hm := congrArg (fun M : Shape n => M i j) (Matrix.mul_nonsing_inv D hd)
    change (D * D⁻¹) i j = _ at hm
    rw [Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hm
    have he : (∑ l ∈ Finset.univ.erase i, D i l * solve D k l j) =
        ∑ l ∈ Finset.univ.erase i, D i l * D⁻¹ l j := by
      apply Finset.sum_congr rfl
      intro l h
      have hne := (Finset.mem_erase.mp h).1
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · rw [ih l (by omega)]
      · rw [hl _ _ hgt,zero_mul,zero_mul]
    rw [solve,Matrix.of_apply,he,div_eq_iff hn]
    change _ = (1 : Shape n) i j at hm
    rw [← hm,add_sub_cancel_right,mul_comm]

theorem inverse (D : Shape n) (hl : Lower D) (hd : IsUnit D.det) : solve D n = D⁻¹ := by
  ext i j
  exact exact_rows D hl hd n i j i.isLt

end FlatnessBits.Central
