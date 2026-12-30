/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.DualInspect

/-! If all recession directions lie on one line and both signs occur,
a coordinate optimization must return a usable direction. The line
itself is not supplied, even in the costed procedure. -/
namespace EllipsoidCut.Grid.FreeAxis
open EncodingSize FixedQuery Homogeneous Support
open Truncate (directions)
open scoped Matrix
variable {n : ℕ}

/-- Intrinsic condition on the recession cone. No vector is input. -/
def LineCone (P : Set (V n)) :=
  ¬ Pointed P ∧ ∀ u ∈ directions P, u ≠ 0 → ∀ v ∈ directions P, ∃ t : ℝ, v = t • u

lemma opposite {P : Set (V n)} (h : LineCone P) :
    ∃ d ∈ directions P, -d ∈ directions P ∧ d ≠ 0 := by
  by_contra! he
  exact h.1 fun d hd hn => he d hd hn

lemma annihilate {P : Set (V n)} (hne : P.Nonempty) (h : LineCone P)
    {u : V (n+1)} (hu : u ∈ polar P) {v : V n} (hv : v ∈ directions P) :
    rest u ⬝ᵥ v = 0 := by
  obtain ⟨d,hd,hn,h0⟩ := opposite h
  have hx : u ∈ Replay.support P := hu.2
  have ht := support_direction hne hx hd
  have hl := support_direction hne hx hn
  rw [dotProduct_neg] at hl
  obtain ⟨t,rfl⟩ := h.2 d hd h0 v hv
  rw [dotProduct_smul,smul_eq_mul,show rest u ⬝ᵥ d = 0 by linarith,mul_zero]

lemma coordinate {P : Set (V n)} (h : LineCone P) :
    ∃ i : Fin n, ∃ d ∈ directions P, 0 < d i := by
  obtain ⟨d,hd,hn,h0⟩ := opposite h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h0
  change d i ≠ 0 at hi
  rcases lt_or_gt_of_ne hi with hi|hi
  · exact ⟨i,-d,hn,neg_pos.mpr hi⟩
  · exact ⟨i,d,hd,hi⟩

structure Found (n : ℕ) where
  i : Fin n
  d : Vec n

def Found.good (w : Found n) (P : Set (V n)) :=
  realVec w.d ∈ directions P ∧ 0 < realVec w.d w.i

def scan (p : Solver n) : List (Fin n) → Option (Found n) × ℕ
  | [] => (none,1)
  | i::l =>
    let z := p.ask (Reduce.axis i)
    let w := 8*(n+1)+(z.2+z.1.size)
    match z.1 with
    | .improve d => (some ⟨i,d⟩,w+rationalVector d+3)
    | _ =>
      let y := scan p l
      (y.1,w+y.2)

lemma scan_spec {P : Set (V n)} (hne : P.Nonempty) (p : Solver n)
    (ok : ∀ q, Valid P q (p.ask q).1) (l : List (Fin n)) :
    match (scan p l).1 with
    | none => ∀ i ∈ l, ∀ d ∈ directions P, d i ≤ 0
    | some v => v.good P := by
  induction l with
  | nil => simp [scan]
  | cons i l ih =>
    have ho := ok (Reduce.axis i)
    rw [scan]
    cases e : (p.ask (Reduce.axis i)).1 <;> rw [e] at ho
    case empty => exact (hne.ne_empty ho).elim
    case improve d => exact ⟨ho.2.1,by simpa only [Reduce.axis_dot] using ho.2.2⟩
    case point x =>
      dsimp only
      cases ey : (scan p l).1 <;> rw [ey] at ih
      case some => exact ih
      case none =>
        intro j hj d hd
        rcases List.mem_cons.mp hj with h|h
        · subst j
          have hv := ho.2 _ (hd _ ho.1 1 zero_le_one)
          rw [one_smul,dotProduct_add,Reduce.axis_dot,Reduce.axis_dot] at hv
          linarith only [hv]
        · exact ih _ h _ hd

lemma found {P : Set (V n)} (hne : P.Nonempty) (h : LineCone P) (p : Solver n)
    (ok : ∀ q, Valid P q (p.ask q).1) :
    ∃ v, (scan p (List.finRange n)).1 = some v ∧ v.good P := by
  have ht := scan_spec hne p ok (List.finRange n)
  cases e : (scan p (List.finRange n)).1 <;> rw [e] at ht
  case none =>
    obtain ⟨i,d,hd,hi⟩ := coordinate h
    exact (hi.not_ge (ht i (List.mem_finRange i) d hd)).elim
  case some v => exact ⟨v,rfl,ht⟩

end EllipsoidCut.Grid.FreeAxis
