/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelFamily

/-! Output accounting for bounded feasibility and the existing
coordinate truncation applied to an arbitrary paid separator. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery Opaque Eliminate
variable {n H : ℕ}

lemma stage_paid (p : Source (n+1)) {x : Vec (n+1)}
    (h : (stage H p).1 = .done (.yes x)) :
    rationalVector x ≤ (stage H p).2 := by
  simp only [stage] at h ⊢
  cases e : (Reduce.search _ _ _).1 <;> rw [e] at h
  case found y =>
    cases h
    unfold Reduce.search at e ⊢
    exact (DualLevel.paid_loop _ _ _ _ _ e).trans ((Nat.le_add_left _ _).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
  case impossible => cases h
  case thin E =>
    dsimp only at h
    cases he : (extract E H).1 with
    | none => rw [he] at h; cases h
    | some a => rw [he] at h; cases a <;> cases h

lemma back_paid (h : Chart n) (z : Answer n) {x : Vec (n+1)}
    (he : (back h z).1 = .yes x) : rationalVector x ≤ (back h z).2 := by
  cases z with
  | yes q =>
    simp only [back] at he ⊢
    cases he
    exact (extend_le h q).1.trans (Nat.le_add_right _ _)
  | _ => contradiction

lemma descend_paid (n : ℕ) (p : Source (n+1)) {x : Vec (n+1)}
    (h : (descend H n p).1 = .yes x) : rationalVector x ≤ (descend H n p).2 := by
  cases n with
  | zero =>
    simp only [descend,line] at h ⊢
    cases e : (LineQuery.one p 0 H).1 <;> rw [e] at h <;> try contradiction
    case finite y v =>
      cases h
      exact (LineQuery.writes _ _ _ e).trans (Nat.le_add_right _ _)
  | succ n =>
    rw [descend] at h ⊢
    dsimp only at h ⊢
    cases e : (stage H p).1 <;> rw [e] at h
    case done v =>
      cases h
      exact (stage_paid _ e).trans (Nat.le_add_right _ _)
    case lower g => exact (back_paid _ _ h).trans (Nat.le_add_left _ _)

lemma paid (r : Parameters) (L : ℕ) (p : Source n) {x : Vec n}
    (h : (decideSet r L p).1 = .yes x) : rationalVector x ≤ (decideSet r L p).2 := by
  cases n with
  | zero => simp [rationalVector_eq_sum]
  | succ n => exact (descend_paid n p h).trans (Nat.le_add_left _ _)

def clip (H : ℕ) (p : Source n) : Source n where
  ask := (wrap H p.code).run
  writes := by
    intro q a b e
    simp only [wrap,Opaque.call] at e ⊢
    split at e <;> rename_i he
    · rw [if_pos he]
      exact (p.writes q e).trans (Nat.le_add_left _ _)
    · rw [if_neg he]
      exact (answer_length _ _ e).trans (Nat.le_add_left _ _)

end EllipsoidCut.Grid.ShapePanel
