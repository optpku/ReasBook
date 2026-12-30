/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReturnControl

namespace FlatnessBits.ReturnControl
variable [Driver]
open Driver (amp basic super)
open LiftPath BranchTape SystemReader
open PathCursor (Active View answer point Legal legal body_ok prefix_ok)
variable {k : ℕ}

def batch (k : ℕ) (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :=
  match Driver.writers with
  | none => Driver.batch k (PathCursor.emit k s xs h rs)
  | some w => w.children k s xs h rs

theorem batch_cost (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :
    Related k (batch k s xs h rs) (FrameCursor.batch k s xs h rs) := by
  rw [batch]
  cases Driver.writers with
  | none => exact collected (PathCursor.item k s xs h) rs (PathCursor.valid s xs h rs)
  | some w =>
    obtain ⟨y,t,u,ht,hu,hb⟩ := w.children_cost s xs h rs
    simp only [hu,ht,Related,true_and]
    exact hb

abbrev expand (s : Input) (d : Fin s.n → ℤ) :=
  match Driver.frontier with
  | none => PathCarry.children s d
  | some f => f.run s d

theorem expand_cost : FrontierBound amp expand := by
  unfold expand
  cases Driver.frontier with
  | some f => exact f.bound
  | none =>
    intro n s xs d tail u v _ _
    rcases e : PathCarry.children s d with _ | ⟨rs,t⟩
    · exact .inl ⟨e,rfl⟩
    · exact .inr ⟨rs,t,t,e,rfl,basic n _⟩

theorem add_pair {α : Type} {x y : Option (α × ℕ)} {u v : ℕ}
    (h : Related k x y) (hc : u ≤ amp k v) :
    Related k (x.map fun z ↦ (z.1, u+z.2)) (y.map fun z ↦ (z.1, v+z.2)) := by
  rcases x with _|⟨a,t⟩ <;> rcases y with _|⟨b,w⟩ <;>
    simp only [Option.map_none, Option.map_some, Related] at h ⊢
  exact ⟨h.1,(Nat.add_le_add hc h.2).trans (super k v w)⟩

def direction (k : ℕ) (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw)
    (xs : Bits) : Option (Sum Bits Bits × ℕ) := do
  let (d, tail, u) ← ReadSystem.many CompactSigned.int s.n xs
  let v ← TagReader.finish tail
  let (rs, t) ← expand s d
  return ← (batch k s raw h rs).map fun z ↦ (z.1, u+v+t+z.2)

theorem direction_cost (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw) (xs : Bits) :
    Related k (direction k s raw h xs) (FrameCursor.direction k s raw h xs) := by
  rw [direction, FrameCursor.direction]
  rcases hd : ReadSystem.many CompactSigned.int s.n xs with _ | ⟨d, tail, u⟩
  · exact same none
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases hv : TagReader.finish tail with
  | none => exact same none
  | some v =>
    simp only [Option.bind_some]
    rcases expand_cost k s xs d tail u v hd hv with ⟨hx,hy⟩ | ⟨rs,t,w,hx,hy,hb⟩
    · rw [hx,hy];exact same none
    · rw [hx,hy]
      have e := add_pair (batch_cost s raw h rs) hb
      cases ha : batch k s raw h rs <;> cases hb' : FrameCursor.batch k s raw h rs <;>
        simp only [ha,hb',Option.map_none,Option.map_some,Option.bind_none,Option.bind_some,
          Option.pure_def] at e ⊢ <;> exact e

def branch (k : ℕ) (v : View) (h : Active k v) (xs : Bits) :=
  direction k (FieldSystem.pack v.body (body_ok h)) v.raw (prefix_ok h) xs

def dispatch (k : ℕ) (v : View) (h : Active k v) (xs : Bits) (hl : Legal k v xs) :
    Option (Sum Bits Bits × ℕ) :=
  match e : TagReader.tag xs with
  | none => none
  | some (false, bs, t) =>
    let w := Driver.point k v bs (hl bs t e)
    some (.inl w.1, t+w.2)
  | some (true, bs, t) => (branch k v h bs).map fun y ↦ (y.1, t+y.2)

theorem dispatch_cost (v : View) (h : Active k v) (xs : Bits) (hl : Legal k v xs) :
    Related k (dispatch k v h xs hl) (FrameCursor.dispatch k v h xs hl) := by
  rw [dispatch, FrameCursor.dispatch]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · exact same _
  · rename_i bs t
    obtain ⟨heq, hb⟩ := Driver.point_cost k v bs (hl bs t he)
    exact ⟨congrArg Sum.inl heq, pad k t hb⟩
  · exact shift (direction_cost _ _ (prefix_ok h) _) id _

def visit (k : ℕ) (v : View) (h : Active k v) : Option (Sum Bits Bits × ℕ) :=
  match e : answer k v h with
  | none => none
  | some (xs, t) => (dispatch k v h xs (legal h e)).map fun a ↦ (a.1, t+a.2)

theorem visit_cost (v : View) (h : Active k v) :
    Related k (visit k v h) (FrameCursor.visit k v h) := by
  rw [visit, FrameCursor.visit]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · exact same _
  · exact shift (dispatch_cost _ h _ (legal h he)) id _

end FlatnessBits.ReturnControl

namespace FlatnessBits.ReturnControl
variable [Driver]
open Driver (amp basic super)
open FrameCursor (active Good)
open MarkerQueue (Packet Live)
open PathCursor (View)
open BatchLoop (Action)
variable {k : ℕ}

theorem live_next {v : View} {tail ts : Bits} {t : ℕ} (h : Good k v tail)
    (he : visit k v (active h) = some (.inr ts, t)) :
    Live k (WireJoin.push ts tail).1 := by
  obtain ⟨u, hu, _⟩ := paid (visit_cost v _) he
  exact FrameCursor.live_next h hu

def move (k : ℕ) (v : View) (tail : Bits) (i : ℕ) (h : Good k v tail) :
    Option (Action k × ℕ) :=
  match hu : visit k v (active h) with
  | none => none
  | some (.inl z, t) => some (.found z, i+t)
  | some (.inr ts, t) =>
    let w := WireJoin.push ts tail
    some (.next ⟨w.1, live_next h hu⟩, i+t+w.2)

theorem move_cost (k : ℕ) (v : View) (tail : Bits) (i : ℕ) (h : Good k v tail) :
    Related k (move k v tail i h) (FrameCursor.move k v tail i h) := by
  have hv := visit_cost v (active h)
  rw [move, FrameCursor.move]
  split <;> rename_i ha <;> split <;> rename_i hb <;> rw [ha, hb] at hv <;>
    simp only [Related, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at hv ⊢
  all_goals obtain ⟨rfl, ht⟩ := hv
  · exact ⟨rfl, pad k i ht⟩
  · exact ⟨rfl, pad' k _ (pad k i ht)⟩

def step (p : Packet k) (hn : p.val ≠ []) :=
  let a := FrameCursor.read k p.val (FrameCursor.present hn)
  move k a.1 a.2.1 a.2.2 (FrameCursor.head p hn)

theorem step_cost (p : Packet k) (hn : p.val ≠ []) :
    Related k (step p hn) (FrameCursor.step p hn) :=
  move_cost _ _ _ _ (FrameCursor.head p hn)

end FlatnessBits.ReturnControl
