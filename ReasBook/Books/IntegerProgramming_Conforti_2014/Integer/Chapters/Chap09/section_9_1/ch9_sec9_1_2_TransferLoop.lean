/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VisitTransfer

namespace FlatnessBits.TransferLoop
open ReturnControl (Driver)
open MarkerQueue (Packet)
open FrameGate (Valid route restore_queue rank)
open FrameEntry (state)
open BatchLoop (Action)
variable [Driver] {k : ℕ}

def tape (a : Action k) := (state a).1 :: (state a).2

def extra : Action k → ℕ
  | .found z => 2*z.length+6
  | .next _ => 0

def move (k : ℕ) (v : PathCursor.View) (tail : Bits) (i : ℕ) (h : FrameCursor.Good k v tail) :=
  (ReturnControl.visit k v (FrameCursor.active h)).map fun a ↦
    let w := VisitTransfer.send a.1 tail
    (w.1, i+a.2+w.2)

/-- The later gate receives exactly the action word. Only a terminal
answer needs an extra charge for copying its bits into that word. -/
def Match : Option (Bits × ℕ) → Option (Action k × ℕ) → Prop
  | none, none => True
  | some (xs, t), some (a, u) => xs = tape a ∧ t ≤ u+extra a
  | _, _ => False

theorem move_spec (k : ℕ) (v : PathCursor.View) (tail : Bits) (i : ℕ)
    (h : FrameCursor.Good k v tail) :
    Match (move k v tail i h) (ReturnControl.move k v tail i h) := by
  rw [move, ReturnControl.move]
  split <;> rename_i he <;> simp only [he]
  · trivial
  · simp only [Option.map_some, VisitTransfer.sent, VisitTransfer.word, VisitTransfer.elapsed,
      Match, tape, state, extra]
    exact ⟨True.intro, by omega⟩
  · simp only [Option.map_some, VisitTransfer.sent, VisitTransfer.word, VisitTransfer.elapsed,
      Match, tape, state, extra, WireJoin.push_eq, QueueOutput.pushed]
    exact ⟨True.intro, by omega⟩

def step (p : Packet k) (hn : p.val ≠ []) :=
  let a := FrameCursor.read k p.val (FrameCursor.present hn)
  move k a.1 a.2.1 a.2.2 (FrameCursor.head p hn)

theorem matches_step (p : Packet k) (hn : p.val ≠ []) :
    Match (step p hn) (ReturnControl.step p hn) :=
  move_spec _ _ _ _ (FrameCursor.head p hn)

theorem projects {p : Packet k} {hn : p.val ≠ []} {xs : Bits} {t : ℕ}
    (h : step p hn = some (xs, t)) :
    ∃ a u, FrameCursor.step p hn = some (a, u) ∧ xs = tape a := by
  have hm := matches_step p hn
  rw [h] at hm
  rcases he : ReturnControl.step p hn with _|⟨a, u⟩ <;> rw [he] at hm
  · exact False.elim hm
  obtain ⟨v, hv, _⟩ := ReturnControl.paid (ReturnControl.step_cost p hn) he
  exact ⟨a, v, hv, hm.1⟩

theorem reflects {p : Packet k} {hn : p.val ≠ []} {a : Action k} {t : ℕ}
    (h : FrameCursor.step p hn = some (a, t)) :
    ∃ u, step p hn = some (tape a, u) ∧ u ≤ Driver.amp k t + extra a := by
  obtain ⟨w, hw, hb⟩ := ReturnControl.transfer (ReturnControl.step_cost p hn) h
  have hm := matches_step p hn
  rw [hw] at hm
  rcases he : step p hn with _|⟨xs, u⟩ <;> rw [he] at hm
  · exact False.elim hm
  obtain ⟨rfl, hu⟩ := hm
  exact ⟨u, rfl, by omega⟩

theorem legal {p : Packet k} {hn : p.val ≠ []} {xs : Bits} {t : ℕ}
    (h : step p hn = some (xs, t)) : Valid k xs := by
  obtain ⟨a, _, _, rfl⟩ := projects h
  exact FrameEntry.valid a

theorem decrease {xs ys zs : Bits} {i u : ℕ} (h : Valid k xs)
    (e : route xs = some (.inr ys, i))
    (hs : step (k := k) ⟨ys, (restore_queue h e).1⟩ (restore_queue h e).2.1 = some (zs, u)) :
    rank zs (legal hs) < rank xs h := by
  obtain ⟨a, _, ha, rfl⟩ := projects hs
  have eq : (FrameGate.pack a).1 = tape a := by
    cases a <;> simp [FrameGate.pack, FrameGate.marked, tape, state]
  have he := FrameGate.advance h e ha
  exact (show ∀ w, w = tape a → ∀ hv : Valid k w, rank w hv < rank xs h →
    rank (tape a) (legal hs) < rank xs h from by rintro _ rfl _ hh;exact hh) _ eq _ he

def loop (k : ℕ) (xs : Bits) (h : Valid k xs) : Option (Bits × ℕ) :=
  match e : route xs with
  | none => none
  | some (.inl bs, t) => some (bs, t)
  | some (.inr ys, i) =>
    let a := restore_queue h e
    match _he : step (k := k) ⟨ys, a.1⟩ a.2.1 with
    | none => none
    | some (zs, u) => (loop k zs (legal _he)).map fun v ↦ (v.1, i+u+v.2)
termination_by rank xs h
decreasing_by exact decrease h e _he

end FlatnessBits.TransferLoop
