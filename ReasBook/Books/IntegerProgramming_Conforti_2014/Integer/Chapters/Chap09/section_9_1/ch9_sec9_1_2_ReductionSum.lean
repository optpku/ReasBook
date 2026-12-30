/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedSearch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedInverse

/-! Charge the normalization of cross products against the measured loads
and products at their actual width. Sum over exactly the entries visited. -/
namespace FlatnessBits.ReductionBudget
open Polynomial

theorem quotient (x y : ℚ) :
    Covers (ReducedQuotient.cost x y) (WordQuotient.cost x y) := by
  intro s hs
  have hw : WordQuotient.width x y + 1 ≤ WordQuotient.cost x y :=
    width _ (.mul (.lit x) (.lit y))
  have hb := (WordRatio.bound _ (x.num * y.den) _ (ReducedQuotient.fits_cross x y).2).trans
    (evalMono WordRatio.limit (show WordQuotient.width x y ≤ s by omega))
  rw [ReducedQuotient.cost,ReducedValue.limit,eval_add,Nat.mul_add]
  refine Nat.add_le_add (Nat.le_mul_of_pos_right _ ?_)
    (hb.trans (Nat.le_mul_of_pos_left _ (by omega)))
  simp only [eval_add,eval_ofNat]
  omega

theorem list {α : Type} (xs : List α) {f g : α → ℕ} (h : ∀ x, Covers (f x) (g x)) :
    Covers (xs.map f).sum (xs.map g).sum := by
  induction xs with
  | nil => exact ReducedSearch.replaceCost 0
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact plus (h x) ih

theorem bounded {t r s : ℕ} {p : Polynomial ℕ} (h : Covers t r) (hr : r ≤ p.eval s) :
    t ≤ (transform p).eval s := by
  exact transfer (z := 0) h hr

end FlatnessBits.ReductionBudget
