/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EndFold

namespace FlatnessBits.EndLimit
open Binary BitRoutine IntegerRows IntegerElim ScaledInequality Interval
open EndRows EndTape EndChoice GraphJoin
open RecordBroadcast (each)
open DescentPacket (wrap framed)
variable {s : Projection.System 1} {v : Fin s.m → Row 1}

def get (test : BitRoutine) (z : Row 1) (u : Bool) :=
  (each (RowFilter.keep test (wrap false))).seq
    ((fallback z).seq (RowLoop.machine (body u)))

theorem candidate (test : BitRoutine) (z : Row 1) (u : Bool) (xs : List (Row 1))
    (f : Row 1 → Bool) (h : ∀ i, test.Emits (fields i) [f i])
    (hs : ∀ r ∈ pad z (xs.filter f), EndOrder.sign u r) :
    ∃ y ∈ pad z (xs.filter f), (∀ r ∈ pad z (xs.filter f),
      EndOrder.score u r ≤ EndOrder.score u y) ∧
      (get test z u).Emits (tape xs) (frame (fields y)) := by
  have hn : pad z (xs.filter f) ≠ [] := by
    cases xs.filter f <;> simp [pad]
  obtain ⟨y,hy,hm,he⟩ := EndFold.output _ hn hs
  exact ⟨y,hy,hm,chain (RowFilter.filtered fields xs f (frame ∘ fields) h (fun i => framed _))
    (chain (EndTape.padded z _) he)⟩

def left := get (RowFilter.neg 0) ![0,-1] false
def right := get (RowFilter.pos 0) ![0,1] true

theorem minimum (h : Represents s v) :
    ∃ x, pivot x < 0 ∧ ratio x = lo s.A s.b ∧
      left.Emits (table v) (frame (fields x)) := by
  obtain ⟨x,hx,hm,he⟩ := candidate _ ![0,-1] false (plain v) _ RowFilter.negative
    (fun _ hr => EndOrder.lower hr)
  obtain ⟨⟨z,hz,eq⟩,hs⟩ := bottom h
  rw [EndTape.tape,RowProduct.items,plain,List.flatMap_map] at he
  refine ⟨x,EndOrder.lower (xs := plain v) hx,le_antisymm (hs x hx) ?_,he⟩
  rw [← eq]
  exact hm _ hz

theorem maximum (h : Represents s v) :
    ∃ x, 0 < pivot x ∧ ratio x = hi s.A s.b ∧
      right.Emits (table v) (frame (fields x)) := by
  obtain ⟨x,hx,hm,he⟩ := candidate _ ![0,1] true (plain v) _ RowFilter.positive
    (fun _ hr => EndOrder.upper hr)
  obtain ⟨⟨z,hz,eq⟩,hs⟩ := top h
  rw [EndTape.tape,RowProduct.items,plain,List.flatMap_map] at he
  refine ⟨x,EndOrder.upper (xs := plain v) hx,le_antisymm ?_ (hs x hx),he⟩
  rw [← eq]
  exact neg_le_neg_iff.mp (show -ratio z ≤ -ratio x from hm _ hz)

def ends (x y : Row 1) := frame (fields x) ++ frame (fields y)
def routine (n : ℕ) := (IntegerProject.routine n).seq (together left right)

theorem pair {n : ℕ} (a : Projection.System (n+1)) :
    let t := Projection.first a
    ∃ x y, pivot x < 0 ∧ 0 < pivot y ∧ ratio x = lo t.A t.b ∧ ratio y = hi t.A t.b ∧
      (routine n).Emits (system a.A a.b) (ends x y) := by
  obtain ⟨w,hw,he⟩ := IntegerProject.eliminates a
  obtain ⟨x,hx,hl,h₁⟩ := minimum hw
  obtain ⟨y,hy,hr,h₂⟩ := maximum hw
  exact ⟨x,y,hx,hy,hl,hr,chain he (concat h₁ h₂)⟩

end FlatnessBits.EndLimit
