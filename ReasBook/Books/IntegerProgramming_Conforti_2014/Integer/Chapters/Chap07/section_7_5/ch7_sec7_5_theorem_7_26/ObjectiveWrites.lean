/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ObjectiveForward

/-! The two returned programs fit the same paid interfaces as their
inputs, including the offset of a cut and the improving direction. -/
namespace EllipsoidCut.Grid.Objective
open EncodingSize FixedQuery Opaque Truncate
open DualLevel
variable {n : ℕ}

lemma combine_paid (x d : Vec n) (v t : ℚ) :
    (Support.forget (combine x d v t).1).size ≤ (combine x d v t).2 := by
  simp only [combine]
  split <;> simp only [Support.forget,Support.Reply.size] <;> omega

lemma opt_paid (a b : Phase) (L : ℕ) (p : Source n) (c : Vec n) :
    (Support.forget (optimize a b L p c).1).size ≤ (optimize a b L p c).2 := by
  simp only [optimize]
  cases he : (first a L p c).1 with
  | none => simp only [Support.forget,Support.Reply.size]; omega
  | some y =>
    obtain ⟨x,v⟩ := y
    dsimp only
    cases (second b (L+rationalVector c) p x c).1 with
    | none => simp only [Support.forget,Support.Reply.size]; omega
    | some z => exact (combine_paid x z.1 v z.2).trans (Nat.le_add_left _ _)

def asOptimizer (a b : Phase) (L : ℕ) (p : Source n) : Support.Solver n where
  ask c :=
    let z := optimize a b L p c
    (Support.forget z.1,z.2+2)

lemma optimizer_cost (a b : Phase) (L : ℕ) (p : Source n) (c : Vec n) :
    (asOptimizer a b L p).cost c ≤ 2*(optimize a b L p c).2+2 := by
  have h := opt_paid a b L p c
  simp only [Support.Solver.cost,asOptimizer]
  omega

def cutSize : Option (Action n) → ℕ
  | some (.cut a b) => rationalVector a+rational b
  | _ => 0

lemma write_size (q : Vec (n+1)) (D : ℕ) (s : Side) (t : Trial n × ℕ) :
    cutSize (write q D s t).1 ≤ (write q D s t).2 := by
  simp only [write]
  cases t.1 <;> simp only [restoreCut,answer,cutSize,put] <;> omega

lemma pick_size (a b : Option (Action n)) :
    cutSize (pick a b) ≤ cutSize a+cutSize b := by
  rcases a with _|(_|_|_|_|_) <;> rcases b with _|(_|_|_|_|_) <;>
    simp [pick,cutSize]

lemma search_size (k e L : ℕ) (q : Vec (n+1)) (t : Side → Trial n × ℕ) :
    cutSize (DualLevel.search k e L q t).1 ≤ (DualLevel.search k e L q t).2 := by
  let D := exponent k e n L (rationalVector q)
  let f := fun s => write q D s (t s)
  have h := (pick_size (f .zero).1 (pick (f .plus).1 (f .minus).1)).trans
    (Nat.add_le_add (write_size q D .zero (t .zero))
      ((pick_size (f .plus).1 (f .minus).1).trans (Nat.add_le_add
        (write_size q D .plus (t .plus)) (write_size q D .minus (t .minus)))))
  refine h.trans ?_
  change (f .zero).2+((f .plus).2+(f .minus).2) ≤
    charge k e n L (rationalVector q)+(f .zero).2+(f .plus).2+(f .minus).2+6
  omega

lemma sections_size (r : Parameters) (k e K d L : ℕ) (p : Support.Solver (n+1))
    (q a : Vec (n+1)) (b : ℚ)
    (he : (ShapePanel.sections r k e K d L p q).1 = .cut a b) :
    rationalVector a+rational b ≤ (ShapePanel.sections r k e K d L p q).2 := by
  let t := fun s => ShapePanel.asTrial (ShapePanel.unboundedSet r K d (L+rationalVector q+1)
    (DualLevel.oracle q (exponent k e n L (rationalVector q)) s p))
  have h := search_size k e L q t
  change (DualLevel.search k e L q t).1.getD .inside = _ at he
  cases hz : (DualLevel.search k e L q t).1 <;> rw [hz] at he h
  · contradiction
  cases he
  exact h.trans (Nat.le_add_right _ _)

def positive (r : Parameters) (k e K d L : ℕ) (p : Support.Solver (n+1)) :
    Source (n+1) where
  ask := ShapePanel.separate r k e K d L p
  writes := by
    intro q a b h
    simp only [ShapePanel.separate] at h ⊢
    split at h <;> rename_i he
    · rw [if_pos he]
      cases h
      have hz := vec_le (v:=(0:Vec (n+1))) fun _ => show rational 0 ≤ 2 by decide
      have ht : rational (-1) ≤ 3 := by decide
      dsimp only
      omega
    · rw [if_neg he]
      exact (sections_size _ _ _ _ _ _ _ _ _ _ h).trans (Nat.le_add_left _ _)

end EllipsoidCut.Grid.Objective
