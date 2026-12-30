/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReplayAdapter

namespace FlatnessBits.ReplaySearch
variable [ReplayAdapter.Backend]
open SharedMarkerSearch (Related same paid shift transfer basic amp pad pad' super rate)
variable {k : ℕ}

def scan (k : ℕ) (xs : Bits) (h : PackedLeaf.Valid k xs) :=
  some (ReplayAdapter.scan k xs h)

theorem scaled {k : ℕ} (xs : Bits) (h : PackedLeaf.Valid k xs) :
    Related k (scan k xs h) (FrameCursor.scan k xs h) := by
  obtain ⟨rs, rfl⟩ := h
  obtain ⟨u, he, hb⟩ := ReplaySpace.scaled rs ⟨rs, rfl⟩
  rw [he]
  exact ⟨ReplayAdapter.same _, ReplayAdapter.scan_bound _ hb⟩

end FlatnessBits.ReplaySearch

namespace FlatnessBits.ReplaySearch
variable [ReplayAdapter.Backend]
open SharedMarkerSearch (Related same paid shift transfer basic amp pad pad' super rate)
open LiftPath BranchTape SystemReader
open PathCursor (Active View answer point Legal legal body_ok prefix_ok)
variable {k : ℕ}

def batch (k : ℕ) (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :=
  let a := PathCursor.emit k s xs h rs
  (scan k a.1 (PathCursor.valid s xs h rs)).map fun b ↦ (PackedLeaf.package a.1 b.1, a.2+b.2)

theorem batch_cost (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :
    Related k (batch k s xs h rs) (FrameCursor.batch k s xs h rs) :=
  shift (scaled _ (PathCursor.valid s xs h rs)) (PackedLeaf.package _) _

def direction (k : ℕ) (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw)
    (xs : Bits) : Option (Sum Bits Bits × ℕ) := do
  let (d, tail, u) ← ReadSystem.many CompactSigned.int s.n xs
  let v ← TagReader.finish tail
  let (rs, t) ← PathCarry.children s d
  return ← (batch k s raw h rs).map fun z ↦ (z.1, u+v+t+z.2)

theorem direction_cost (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw) (xs : Bits) :
    Related k (direction k s raw h xs) (FrameCursor.direction k s raw h xs) := by
  rw [direction, FrameCursor.direction]
  rcases ReadSystem.many CompactSigned.int s.n xs with _ | ⟨d, tail, u⟩
  · exact same none
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases TagReader.finish tail with
  | none => exact same none
  | some v =>
    simp only [Option.bind_some]
    rcases PathCarry.children s d with _ | ⟨rs, t⟩
    · exact same none
    simp only [Option.bind_some]
    have e := shift (batch_cost s raw h rs) id (u+v+t)
    cases ha : batch k s raw h rs <;> cases hb : FrameCursor.batch k s raw h rs <;>
      simp only [ha, hb, Option.map_none, Option.map_some, Option.bind_none, Option.bind_some,
        Option.pure_def, id_eq] at e ⊢ <;> exact e

def branch (k : ℕ) (v : View) (h : Active k v) (xs : Bits) :=
  direction k (FieldSystem.pack v.body (body_ok h)) v.raw (prefix_ok h) xs

def dispatch (k : ℕ) (v : View) (h : Active k v) (xs : Bits) (hl : Legal k v xs) :
    Option (Sum Bits Bits × ℕ) :=
  match e : TagReader.tag xs with
  | none => none
  | some (false, bs, t) =>
    let w := ReplayAdapter.point k v bs (hl bs t e)
    some (.inl w.1, t+w.2)
  | some (true, bs, t) => (branch k v h bs).map fun y ↦ (y.1, t+y.2)

theorem dispatch_cost (v : View) (h : Active k v) (xs : Bits) (hl : Legal k v xs) :
    Related k (dispatch k v h xs hl) (FrameCursor.dispatch k v h xs hl) := by
  rw [dispatch, FrameCursor.dispatch]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · exact same _
  · rename_i bs t
    obtain ⟨heq, hb⟩ := ReplayAdapter.point_cost k v bs (hl bs t he)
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

end FlatnessBits.ReplaySearch

namespace FlatnessBits.ReplaySearch
variable [ReplayAdapter.Backend]
open SharedMarkerSearch (Related same paid shift transfer basic amp pad pad' super rate)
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

end FlatnessBits.ReplaySearch

namespace FlatnessBits.ReplaySearch
variable [ReplayAdapter.Backend]
open SharedMarkerSearch (Related same paid shift transfer basic amp pad pad' super rate)
open FrameGate (Valid)
open FrameEntry (packet gate valid state present Steps returns initial input)
open BatchLoop (Action)
open SystemReader LiftPath BranchTape
variable {k : ℕ}

theorem smaller {b : Bool} {ys : Bits} (h : Valid k (b::ys))
    (he : (gate b ys).1.pc ≠ 8) {a : Action k} {u : ℕ}
    (hs : step (packet h he) (present h he) = some (a, u)) :
    FrameGate.rank _ (valid a) < FrameGate.rank _ h := by
  obtain ⟨_, hh, _⟩ := paid (step_cost _ _) hs
  exact FrameEntry.smaller h he hh

def loop (k : ℕ) (b : Bool) (ys : Bits) (h : Valid k (b::ys)) : Option (Bits × ℕ) :=
  let g := gate b ys
  if he : g.1.pc = 8 then
    some (g.1.written.reverse, g.2)
  else
    match _hs : step (packet h he) (present h he) with
    | none => none
    | some (a, u) =>
      (loop k (state a).1 (state a).2 (valid a)).map fun z ↦ (z.1, g.2+u+z.2)
termination_by FrameGate.rank _ h
decreasing_by exact smaller h he _hs

theorem realize {t n : ℕ} {b : Bool} {ys bs : Bits} (hh : Steps k b ys bs t n)
    (h : Valid k (b::ys)) :
    ∃ v, loop k b ys h = some (bs, v) ∧ bs.length < v ∧ v ≤ amp k t := by
  induction hh with
  | done b ys bs v he =>
    have eq := returns he
    have hs : bs.length < v := FrameEntry.writes (Steps.done (k:=k) b ys bs v he)
    rw [loop, dif_pos (by rw [eq]), eq, List.reverse_reverse]
    exact ⟨v, rfl, hs, (show v ≤ 16*v by omega).trans (basic k v)⟩
  | next b ys p hn a i u bs t n hr hs _ ih =>
    have eq := returns hr
    have he : (gate b ys).1.pc ≠ 8 := by rw [eq];exact (by decide : (9:ℕ) ≠ 8)
    have ep : packet h he = p := Subtype.ext (by change (gate b ys).1.left = _;rw [eq])
    obtain ⟨j, hj, hb⟩ := transfer (step_cost p hn) hs
    have hc : step (packet h he) (present h he) = some (a, j) := by
      subst p
      exact hj
    obtain ⟨v, hv, hl, hu⟩ := ih (valid a)
    rw [loop, dif_neg he]
    split <;> rename_i e <;> rw [hc] at e <;> cases e
    rw [hv, eq]
    exact ⟨i+j+v, rfl, by omega, (Nat.add_le_add (pad k i hb) hu).trans (super k _ _)⟩

end FlatnessBits.ReplaySearch

namespace FlatnessBits.ReplaySearch
variable [ReplayAdapter.Backend]
open SharedMarkerSearch (Related same paid shift transfer basic amp pad pad' super rate)
open SystemReader LiftPath BranchTape
open FrameEntry (input initial)
variable {k : ℕ}

def seed (rs : Queue k) : Option (Sum Bits Bits × ℕ) :=
  let a := WireWriter.collect WireWriter.item rs
  (scan k a.1 (by
    obtain ⟨t, ht, _⟩ := QueueOutput.certified rs
    refine ⟨rs, ?_⟩
    unfold QueueOutput.emit at ht
    simp only [a, WireWriter.collect_eq, WireWriter.item_eq, ht])).map
    fun b ↦ (PackedLeaf.package a.1 b.1, a.2+b.2)

theorem seed_cost (rs : Queue k) : Related k (seed rs) (FrameCursor.seed rs) := by
  unfold seed FrameCursor.seed
  exact shift (scaled _ _) (PackedLeaf.package _) _

theorem seed_good (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a)
    {y : Sum Bits Bits} {t : ℕ} (he : seed a.toList = some (y, t)) : WireStart.Good s.n y := by
  obtain ⟨u, hu, _⟩ := paid (seed_cost _) he
  exact FrameCursor.seed_good s a ha hu

def resume (s : Input) (a : LiftPath.Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a) : Option (Bits × ℕ) :=
  match he : seed a.toList with
  | none => none
  | some (y, t) =>
    (loop s.n (input y).1 (input y).2 (initial (seed_good s a ha he))).map
      fun z ↦ (z.1, t+z.2)

def start (s : Input) (xs : Bits) (h : xs = s.encode) : Option (Bits × ℕ) :=
  match he : DirectInitial.initial s.A s.b xs h with
  | none => none
  | some (a, t) => (resume s a (WireStart.legal s xs h he)).map fun v ↦ (v.1, t+v.2)

def solve (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) :=
  let z := DirectHeader.systemInput k xs h
  (start z.1 xs (by
    obtain ⟨s, rfl, hs⟩ := h
    simp only [z, DirectHeader.decoded s k hs])).map (fun a ↦ (a.1, z.2+a.2))

theorem written (s : Input) (hs : s.n ≤ k) {a : Answer s.n} {t v : ℕ} {bs : Bits}
    (h : DirectInitial.initial s.A s.b s.encode rfl = some (a, t))
    (hv : resume s a (WireStart.legal _ _ _ h) = some (bs, v)) :
    solve k s.encode ⟨s, rfl, hs⟩ = some (bs, MarkerHeader.cost s+(t+v)) := by
  simp only [solve, DirectHeader.decoded s k hs]
  rw [start]
  split <;> rename_i he <;> rw [h] at he <;> cases he
  rw [hv]
  rfl

end FlatnessBits.ReplaySearch

namespace FlatnessBits.ReplaySearch
variable [ReplayAdapter.Backend]
open SharedMarkerSearch (Related same paid shift transfer basic amp pad pad' super rate)
open SystemReader Polynomial
open FrameEntry (shorten start_tag input initial)

/-- The initial batch and all later batches send the output of the path
machine through the selected replay backend. The search bound covers the charged subtotals.
The path machine has its own instruction bound in RawRecord.path_produces. -/
theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z w q,
    solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, w) ∧
    FrameEntry.solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, q) ∧
    TapeEnd.valid A b z ∧ (system A b).length + (TapeReplay.encode z).length < w ∧
    w ≤ amp k q ∧ w + (TapeReplay.encode z).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨f, hf⟩ := FrameGate.checked k
  refine ⟨(C (7*k.factorial)*(16*f)+21+C (3*k.factorial))*(16*f), ?_⟩
  intro m A b
  obtain ⟨z, a, d, y, u, xs, i, t, zs, c, hd, hu, hm, hw, _, _, hz, _, hb⟩ := hf A b
  obtain ⟨v, n, hv, eq, hn⟩ := shorten (start_tag hm) hw
  let s : Input := ⟨m, k, A, b⟩
  have ha := WireStart.legal s s.encode rfl hd
  have hold : FrameEntry.resume s a ha = some (TapeReplay.encode z, u+v) := by
    rw [FrameEntry.resume]
    split <;> rename_i he <;> rw [hu] at he <;> cases he
    rw [FrameEntry.realize hv];rfl
  obtain ⟨j, hj, hju⟩ := transfer (seed_cost _) hu
  obtain ⟨w, hw', hl, hv'⟩ := ReplaySearch.realize hv (initial (seed_good s a ha hj))
  have hr : resume s a ha = some (TapeReplay.encode z, j+w) := by
    rw [resume]
    split <;> rename_i he <;> rw [hj] at he <;> cases he
    rw [hw'];rfl
  have hp : (system A b).length < MarkerHeader.cost s := PackedLeaf.system_paid s
  change MarkerHeader.cost s + _ + _ ≤ _ at hb
  have hc := pad k (MarkerHeader.cost s) (pad k d
    ((Nat.add_le_add hju hv').trans (super k u v)))
  refine ⟨z, _, _, written s le_rfl hd hr, FrameEntry.written s le_rfl hd hold, hz, by omega, hc, ?_⟩
  simp only [eval_mul, eval_add, eval_C, eval_ofNat]
  have add := (Nat.add_le_add hc (show (TapeReplay.encode z).length ≤
      amp k (TapeReplay.encode z).length from
        (by omega : (TapeReplay.encode z).length ≤ 16*(TapeReplay.encode z).length).trans (basic _ _))).trans
    (super k _ _)
  refine add.trans ?_
  unfold amp rate
  gcongr <;> omega

end FlatnessBits.ReplaySearch
