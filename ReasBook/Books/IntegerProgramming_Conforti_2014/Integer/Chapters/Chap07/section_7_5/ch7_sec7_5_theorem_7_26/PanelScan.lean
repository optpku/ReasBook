/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelWidth

/-! Inspect the actual integer columns, stop at the first successful
width test, reconstruct its level and select a nonzero pivot. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery Reduce Eliminate
open FlatnessBits.Columns
open scoped Matrix
variable {n H s : ℕ} {E : State (n+1)} {U : ZMatrix (n+1)} {P : Set (V (n+1))}

abbrev Output (n : ℕ) := Option (Option (Chart n)) × ℕ

def pivotIndex (a : Vec (n+1)) := (List.finRange (n+1)).find? (fun i => decide (a i ≠ 0))

def charge (a : Vec (n+1)) := 4*rationalVector a+8*(n+2)^2

def scan (E : State (n+1)) (H : ℕ) (U : ZMatrix (n+1)) :
    List (Fin (n+1)) → Output n
  | [] => (none,1)
  | j::js =>
    let a := column U j
    let z := check E H a
    let w := charge a+z.2
    match z.1 with
    | none =>
      let u := scan E H U js
      (u.1,w+u.2)
    | some none => (some none,w)
    | some (some b) => ((pivotIndex a).map fun i => some ⟨i,a,b⟩,w)

def Correct (P : Set (V (n+1))) (w : ℕ) : Option (Chart n) → Prop
  | none => P = ∅
  | some h => h.Valid P ∧ rationalVector h.a + rational h.b ≤ w

lemma correct_mono {z : Option (Chart n)} {u w : ℕ} (h : Correct P u z) (hw : u ≤ w) :
    Correct P w z := by
  cases z
  · exact h
  · exact ⟨h.1,h.2.trans hw⟩

lemma scan_ok (hp : Hull P H) (hc : P ⊆ E.carrier) (hu : IsUnit U.det)
    (js : List (Fin (n+1))) (hn : ∃ j ∈ js, Narrow E H (column U j)) :
    ∃ z, (scan E H U js).1 = some z ∧ Correct P (scan E H U js).2 z := by
  induction js with
  | nil => simp at hn
  | cons j js ih =>
    have hk := check_ok hp hc (integral U j)
    simp only [scan]
    cases he : (check E H (column U j)).1 with
    | none =>
      rw [he] at hk
      obtain ⟨z,hz,hc'⟩ := ih (by
        obtain ⟨i,hi,hh⟩ := hn
        rcases List.mem_cons.mp hi with rfl|h
        · exact False.elim (hk hh)
        exact ⟨i,h,hh⟩)
      exact ⟨z,hz,correct_mono hc' (Nat.le_add_left _ _)⟩
    | some b =>
      rw [he] at hk
      cases b with
      | none => exact ⟨none,rfl,hk.2⟩
      | some b =>
        cases hi : pivotIndex (column U j) with
        | none =>
          obtain ⟨i,h⟩ := nonzero hu j
          exact False.elim ((List.find?_eq_none.mp hi i (List.mem_finRange _))
            (decide_eq_true h))
        | some i =>
          refine ⟨some ⟨i,column U j,b⟩,rfl,⟨of_decide_eq_true (List.find?_some (p:=fun k => decide (column U j k ≠ 0)) hi),hk.2⟩,
            Nat.add_le_add ?_ (check_paid he)⟩
          dsimp only [charge]
          omega

def scanCost (d s H : ℕ) := 4*(d*s)+8*(d+1)^2+checkCost d s H

lemma scan_le (hc : ∀ i, rational (E.c i) ≤ s) (hq : ∀ i j, rational (E.Q i j) ≤ s)
    (hu : ∀ i j, rational (column U j i) ≤ s) (js : List (Fin (n+1))) :
    (scan E H U js).2 ≤ js.length*scanCost (n+1) s H+1 := by
  induction js with
  | nil => simp [scan]
  | cons j js ih =>
    have h : charge (column U j)+(check E H (column U j)).2 ≤ scanCost (n+1) s H :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (vec_le (fun i => hu i j))) _)
        (check_le hc hq (fun i => hu i j) H)
    simp only [scan,List.length_cons,Nat.succ_mul]
    cases (check E H (column U j)).1 with
    | none => dsimp only; omega
    | some b => cases b <;> dsimp only <;> omega

end EllipsoidCut.Grid.ShapePanel
