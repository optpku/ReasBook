/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.AxisCost

/-! Validate the reconstructed candidate before issuing a result. In the
unbounded case include both a feasible point and an improving direction. -/
namespace EllipsoidCut.Grid.Axis
open EncodingSize FixedQuery
open scoped Matrix

def inside {n : ℕ} : Action n → Bool
  | .inside => true
  | _ => false

lemma inside_iff {n : ℕ} {P : Set (V n)} (s : LinearSeparationSolver P) (x : Vec n) :
    inside (s.program.run x).1.1 = true ↔ realVec x ∈ P := by
  have h := (s.execution x).1
  cases e : (s.program.run x).1.1 <;> rw [e] at h
  case inside => exact iff_of_true rfl h
  case cut a b => exact iff_of_false (by simp [inside]) (fun hx => h.2.not_ge (h.1 _ hx))
  all_goals contradiction

def check (p : Plan 1) (c : Vec 1) (D : ℕ) : Option ℚ → Result 1 × ℕ
  | none => (.empty,1)
  | some x =>
    let d := direction c
    let y := point d x
    let q := p.run y
    let w := 3+put ((Cell.read d).mul (Cell.read x))+q.2
    if inside q.1.1 then
      let cost := w+rational x+(D+4)+rationalVector c+rationalVector y+3
      if x = radius D ∧ c 0 ≠ 0 then (.ray y (fun _ => d),cost+3)
      else
        let v := QueryBits.dot c y
        (.finite y v.1,cost+v.2+rational v.1)
    else (.empty,w)

lemma finite_opt {P : Set (V 1)} {c : Vec 1} {x : ℚ} {D : ℕ}
    (h : Target P (direction c) D x) (hx : ¬ (x = radius D ∧ c 0 ≠ 0)) :
    Optimizes P c (.vertex (point (direction c) x)) := by
  refine ⟨h.mem,fun z hz => ?_⟩
  simp only [dotProduct,Fin.sum_univ_one,realVec,point,Rat.cast_mul]
  by_cases hc : c 0 = 0
  · simp [hc]
  have hh := mul_le_mul_of_nonneg_left (h.opt (fun e => hx ⟨e,hc⟩) _ hz) (product c).1
  rw [undo (oriented c),mul_assoc] at hh
  exact hh

lemma check_ok {P : Set (V 1)} (s : LinearSeparationSolver P) (c : Vec 1) {x : ℚ} {D : ℕ}
    (h : Target P (direction c) D x) :
    Correct P c (check s.program c D (some x)).1 := by
  simp only [check,inside_iff,h.mem,if_true]
  split
  · rename_i ht
    refine ⟨h.mem,?_,h.recession ht.1⟩
    simpa [dotProduct,realVec] using (product c).2 ht.2
  · exact ⟨finite_opt h (by assumption),QueryBits.dot_eq _ _⟩

def one (p : Plan 1) (c : Vec 1) (D : ℕ) :=
  let r := locate p (direction c) D
  let v := check p c D r.1
  (v.1,rationalVector c+3+r.2+v.2)

theorem one_ok {P : Set (V 1)} {m L : ℕ} {A : Matrix (Fin m) (Fin 1) ℚ} {b : Fin m → ℚ}
    (e : P = rational_matrix_polyhedron A b)
    (ha : ∀ i j, rational (A i j) ≤ L) (hb : ∀ i, rational (b i) ≤ L)
    (s : LinearSeparationSolver P) (c : Vec 1) :
    Correct P c (one s.program c (bits L)).1 := by
  by_cases he : P.Nonempty
  · obtain ⟨x,hx⟩ := target ha hb (e ▸ he) (oriented c)
    rw [← e] at hx
    obtain ⟨hr,_⟩ := locate_spec s.program (oriented c) (bits L)
      (fun q hq => (s.program.cost_le q).trans (poly_mono s.program.budget hq))
    have hu := hr.trans (near hx s)
    simp only [one,hu]
    exact check_ok s c hx
  · have h0 := Set.not_nonempty_iff_eq_empty.mp he
    simp only [one]
    cases (locate s.program (direction c) (bits L)).1 with
    | none => exact h0
    | some x =>
      have hn : ¬ inside (s.program.run (point (direction c) x)).1.1 = true :=
        fun ha => he ⟨_,(inside_iff s _).mp ha⟩
      simp only [check,if_neg hn]
      exact h0

def checkCost (D Q W U : ℕ) :=
  let Y := pointBits W
  3+(Cell.cap Y+Y)+U+W+(D+4)+Q+Y+3+3+QueryBits.bound (Q+Y)+(2*(Q+Y)+3)

lemma check_cost (p : Plan 1) (c : Vec 1) (D : ℕ) {W U : ℕ} {r : Option ℚ}
    (hw : SizeQ W r) (hu : ∀ q, rationalVector q ≤ pointBits W → (p.run q).2 ≤ U) :
    (check p c D r).2 ≤ checkCost D (rationalVector c) W U := by
  cases r with
  | none => simp only [check,checkCost]; omega
  | some x =>
    have hh := hw x rfl
    obtain ⟨hy,hc⟩ := point_size (oriented c) hh
    have ht := hu _ hy
    have ha := Nat.add_le_add_left hy (rationalVector c)
    have hd := (QueryBits.dot_cost_le c (point (direction c) x)).trans (QueryBits.bound_mono ha)
    have hs := (QueryBits.dot_size_le c (point (direction c) x)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 3)
    simp only [check,checkCost]
    split
    · split <;> dsimp only <;> omega
    · dsimp only; omega

def oneCost (π : Polynomial ℕ) (L Q D : ℕ) :=
  let B := pointBits (register D (steps D))
  let W := resultBits D
  Q+3+locateCost D (π.eval (L+B))+checkCost D Q W (π.eval (L+pointBits W))

lemma one_le {L : ℕ} (π : Polynomial ℕ) (p : Plan 1)
    (speed : ∀ q, (p.run q).2 ≤ π.eval (L+rationalVector q)) (c : Vec 1) (D : ℕ) :
    (one p c D).2 ≤ oneCost π L (rationalVector c) D := by
  have all (W : ℕ) (q : Vec 1) (hq : rationalVector q ≤ W) :=
    (speed q).trans (poly_mono π (Nat.add_le_add_left hq L))
  obtain ⟨_,hw,hl⟩ := locate_spec p (oriented c) D (all _)
  exact Nat.add_le_add (Nat.add_le_add_left hl _) (check_cost p c D hw (all _))

end EllipsoidCut.Grid.Axis
