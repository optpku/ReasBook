/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Algorithm

/-! Exercise 9.10. Iterated polynomial bounds for a queue of residuals.
An iteration allows one expansion. The gain estimate keeps previous
instruction counts when the remaining queue size changes. -/
namespace FlatnessBits.QueuePolynomial
open Polynomial

noncomputable def iter (p : Polynomial ℕ) : ℕ → Polynomial ℕ
  | 0 => X
  | n + 1 => (iter p n).comp (X + p)

theorem base (p : Polynomial ℕ) (x : ℕ) : (iter p 0).eval x = x := by
  rw [iter, eval_X]

theorem step (p : Polynomial ℕ) (n x : ℕ) :
    (iter p (n + 1)).eval x = (iter p n).eval (x + p.eval x) := by
  rw [iter, eval_comp, eval_add, eval_X]

theorem mono (p : Polynomial ℕ) {i j x y : ℕ} (hi : i ≤ j) (hx : x ≤ y) :
    (iter p i).eval x ≤ (iter p j).eval y := by
  induction hi with
  | refl => exact evalMono _ hx
  | step _ ih =>
    rw [step]
    exact ih.trans (evalMono _ (Nat.le_add_right _ _))

theorem gain (p : Polynomial ℕ) (n : ℕ) {t x y : ℕ} (h : t + x ≤ y) :
    t + (iter p n).eval x ≤ (iter p n).eval y := by
  induction n generalizing x y with
  | zero => rwa [base, base]
  | succ n ih =>
    rw [step, step]
    apply ih
    rw [← Nat.add_assoc]
    exact Nat.add_le_add h (evalMono _ ((Nat.le_add_left _ _).trans h))

theorem pay (p : Polynomial ℕ) {i j x y t : ℕ} (hi : i < j) (h : t + y ≤ x + p.eval x) :
    t + (iter p i).eval y ≤ (iter p j).eval x := by
  apply le_trans _ (mono p (Nat.succ_le_of_lt hi) (le_refl x))
  rw [step]
  exact gain p i h

end FlatnessBits.QueuePolynomial
