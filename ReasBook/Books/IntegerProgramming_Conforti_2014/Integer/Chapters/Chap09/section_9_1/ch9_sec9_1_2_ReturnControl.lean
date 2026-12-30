/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReturnBound

/-! The same cost comparison applies to both control paths. The implementation
below instantiates the interface with verified programs. Batch costs include
writing the entire queue before looking for a leaf. -/
namespace FlatnessBits.ReturnControl
open Polynomial

/-- A replacement writer must pay for the same scan result on both
entry paths, including the time to prepare and write its input. -/
structure Writers (amplify : ℕ → ℕ → ℕ) where
  start : ∀ {k : ℕ}, BranchTape.Queue k → Option (Sum Bits Bits × ℕ)
  children : ∀ (k : ℕ) (s : SystemReader.Input) (xs : Bits), PathSlice.Starts s.n k xs →
    BranchTape.Queue s.n → Option (Sum Bits Bits × ℕ)
  start_cost : ∀ {k : ℕ} (rs : BranchTape.Queue k), ∃ y t u,
    FrameCursor.seed rs = some (y, t) ∧ start rs = some (y, u) ∧ u ≤ amplify k t
  children_cost : ∀ {k : ℕ} (s : SystemReader.Input) (xs : Bits) (h : PathSlice.Starts s.n k xs)
    (rs : BranchTape.Queue s.n), ∃ y t u, FrameCursor.batch k s xs h rs = some (y, t) ∧
      children k s xs h rs = some (y, u) ∧ u ≤ amplify k t

/-- Compare two frontier implementations including rejected directions.
A valid replacement must account for every successful read, even when a
signed magnitude was presented with redundant leading zeroes. -/
def FrontierBound (amp : ℕ → ℕ → ℕ)
    (run : (s : SystemReader.Input) → (Fin s.n → ℤ) → Option (BranchTape.Queue s.n × ℕ)) :=
  ∀ (k : ℕ) (s : SystemReader.Input) (xs : Bits) (d : Fin s.n → ℤ) (tail : Bits) (u v : ℕ),
    ReadSystem.many CompactSigned.int s.n xs = some (d,tail,u) →
    TagReader.finish tail = some v →
    (run s d = none ∧ PathCarry.children s d = none) ∨
    ∃ rs t w, run s d = some (rs,w) ∧ PathCarry.children s d = some (rs,t) ∧
      u+v+w ≤ amp k (u+v+t)

structure Frontier (amp : ℕ → ℕ → ℕ) where
  run : (s : SystemReader.Input) → (Fin s.n → ℤ) → Option (BranchTape.Queue s.n × ℕ)
  bound : FrontierBound amp run

class Driver where
  batch : ℕ → QueueFields.Output → Option (Sum Bits Bits × ℕ)
  point : ∀ (k : ℕ) (v : PathCursor.View) (bs : Bits),
    PathSlice.Valid v.body.width k v.raw bs → Bits × ℕ
  amp : ℕ → ℕ → ℕ
  basic : ∀ k t, t ≤ amp k t
  super : ∀ k t u, amp k t + amp k u ≤ amp k (t+u)
  composition : ∀ k (f : Polynomial ℕ), ∃ g : Polynomial ℕ, ∀ l, g.eval l = amp k (f.eval l)
  batch_cost : ∀ {k} (a : QueueFields.Output) (h : PackedLeaf.Valid k a.1), a.1.length < a.2 →
    ∃ y t c, FrameCursor.scan k a.1 h = some (y,t) ∧
      batch k a = some (PackedLeaf.package a.1 y,c) ∧ c ≤ amp k (a.2+t)
  point_cost : ∀ (k : ℕ) (v : PathCursor.View) (bs : Bits)
      (h : PathSlice.Valid v.body.width k v.raw bs),
    let a := point k v bs h
    let b := PathCursor.point k v bs h
    a.1 = b.1 ∧ a.2 ≤ amp k b.2
  writers : Option (Writers amp) := none
  frontier : Option (Frontier amp) := none

abbrev compiled : Driver where
  batch := ReturnBound.batch
  point := PointReturn.point
  amp := ReturnBound.amp
  basic := ReturnBound.basic
  super := ReturnBound.super
  composition := ReturnBound.composition
  batch_cost := ReturnBound.batch_cost
  point_cost := ReturnBound.point_cost

variable [Driver] {k : ℕ}
open Driver (amp basic super)

theorem increasing (k : ℕ) {a b : ℕ} (h : a ≤ b) : amp k a ≤ amp k b := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (Nat.le_add_right _ _).trans (super k a v)

theorem pad {a b : ℕ} (k t : ℕ) (h : a ≤ amp k b) : t+a ≤ amp k (t+b) :=
  (Nat.add_le_add (basic k t) h).trans (super _ _ _)

theorem pad' {a b : ℕ} (k t : ℕ) (h : a ≤ amp k b) : a+t ≤ amp k (b+t) := by
  rw [Nat.add_comm a,Nat.add_comm b]
  exact pad k t h

/-- Same result on both sides, with a uniform comparison of instruction counts. -/
def Related (k : ℕ) {α : Type} : Option (α × ℕ) → Option (α × ℕ) → Prop
  | none, none => True
  | some (x, t), some (y, u) => x=y ∧ t ≤ amp k u
  | _, _ => False

theorem same {α : Type} (x : Option (α × ℕ)) : Related k x x := by
  rcases x with _ | ⟨x, t⟩
  · trivial
  · exact ⟨rfl, basic k t⟩

theorem shift {α β : Type} {a b : Option (α × ℕ)} (h : Related k a b) (f : α → β) (u : ℕ) :
    Related k (a.map fun x ↦ (f x.1, u+x.2)) (b.map fun x ↦ (f x.1, u+x.2)) := by
  rcases a with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, v⟩ <;>
    simp only [Option.map_none, Option.map_some, Related] at h ⊢
  exact ⟨congrArg f h.1, pad k u h.2⟩

theorem paid {α : Type} {a b : Option (α × ℕ)} {x : α} {t : ℕ} (h : Related k a b)
    (he : a = some (x, t)) : ∃ u, b = some (x, u) ∧ t ≤ amp k u := by
  subst a
  rcases b with _ | ⟨y, u⟩
  · exact False.elim h
  · exact ⟨u, by rw [show x = y from h.1], h.2⟩

theorem transfer {α : Type} {a b : Option (α × ℕ)} {x : α} {t : ℕ} (h : Related k a b)
    (he : b = some (x, t)) : ∃ u, a = some (x, u) ∧ u ≤ amp k t := by
  subst b
  rcases a with _ | ⟨y, u⟩
  · exact False.elim h
  · exact ⟨u, by rw [show y = x from h.1], h.2⟩

theorem collected {α : Type} (f : α → QueueFields.Output) (rs : List α)
    (h : PackedLeaf.Valid k (WireWriter.collect f rs).1) :
    let a := WireWriter.collect f rs
    Related k (Driver.batch k a)
      ((FrameCursor.scan k a.1 h).map fun b ↦ (PackedLeaf.package a.1 b.1,a.2+b.2)) := by
  obtain ⟨y,t,c,he,hc,hb⟩ := Driver.batch_cost _ h (QueueReturn.writer f rs)
  dsimp only
  rw [he,hc]
  exact ⟨rfl,hb⟩

end FlatnessBits.ReturnControl
