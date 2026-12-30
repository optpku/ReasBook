/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameReturn

namespace FlatnessBits.SharedMarkerSearch
open FramedReplay
variable {k : ℕ}

def rate (k t : ℕ) := 7*k.factorial*(16 * t)+21+3*k.factorial
def amp (k t : ℕ) := rate k t * (16 * t)

theorem basic (k t : ℕ) : 16 * t ≤ amp k t :=
  Nat.le_mul_of_pos_left _ (by unfold rate;omega)

theorem super (k t u : ℕ) : amp k t + amp k u ≤ amp k (t+u) := by
  unfold amp
  rw [Nat.mul_add 16, Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by unfold rate;gcongr;omega))
    (Nat.mul_le_mul_right _ (by unfold rate;gcongr;omega))

theorem pad {a b : ℕ} (k t : ℕ) (h : a ≤ amp k b) : t+a ≤ amp k (t+b) := by
  have := basic k t
  exact (Nat.add_le_add (by omega) h).trans (super _ _ _)

theorem pad' {a b : ℕ} (k t : ℕ) (h : a ≤ amp k b) : a+t ≤ amp k (b+t) := by
  rw [Nat.add_comm a, Nat.add_comm b]
  exact pad k t h

theorem scale {a b u v t : ℕ} (h : a ≤ (MarkerStart.budget k.factorial).eval b + 2 * b)
    (hb : 0 < b) (ht : u + b + v ≤ 16 * t) : u+a+v ≤ amp k t := by
  have hm := evalMono (MarkerStart.budget k.factorial) (show b ≤ 16 * t by omega)
  simp only [MarkerStart.budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_pow] at hm h
  rw [show amp k t = 7*k.factorial*(16 * t)^2+(13+3*k.factorial)*(16 * t)+8*(16 * t) by
    unfold amp rate;ring]
  omega

theorem scan_bound {xs : Bits} (h : PackedLeaf.Valid k xs) {t : ℕ}
    (ht : (ReplaySpace.scan k xs h).2 ≤ 16 * t) : (FrameReturn.scan k xs h).2 ≤ amp k t := by
  simp only [FrameReturn.scan, ReplaySpace.scan] at ht ⊢
  split <;> rename_i he <;> split at ht <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · obtain ⟨_, _, _, hv, _⟩ := DirectLeaf.lawful h
    rw [he] at hv
    contradiction
  · exact ht.trans (basic _ _)
  · have g := DirectLeaf.legal he
    obtain ⟨hx, hc⟩ := relative g
    have hp := ReplaySpace.paid g
    rw [ReplaySpace.ticks] at hp
    simp only [FrameReturn.tagged, ReplaySpace.tagged, hx, ← Nat.add_assoc] at ht ⊢
    exact scale hc (by omega) ht

theorem point_cost (k : ℕ) (v : PathCursor.View) (bs : Bits)
    (h : PathSlice.Valid v.body.width k v.raw bs) :
    let a := FrameReturn.point k v bs h
    let b := PathCursor.point k v bs h
    a.1 = b.1 ∧ a.2 ≤ amp k b.2 := by
  obtain ⟨hx, ht⟩ := ReplaySpace.point_cost k v bs h
  obtain ⟨he, hc⟩ := relative (PathSlice.legal h)
  have hp := ReplaySpace.paid (PathSlice.legal h)
  rw [ReplaySpace.ticks] at hp
  simp only [FrameReturn.point, ReplaySpace.point, he] at hx ht ⊢
  exact ⟨hx, scale hc (by omega) (ht.trans (by omega))⟩

end FlatnessBits.SharedMarkerSearch

namespace FlatnessBits.SharedMarkerSearch
variable {k : ℕ}

/-- Same result on both sides, with a uniform comparison of instruction counts. -/
def Related (k : ℕ) {α : Type} : Option (α × ℕ) → Option (α × ℕ) → Prop
  | none, none => True
  | some (x, t), some (y, u) => x=y ∧ t ≤ amp k u
  | _, _ => False

theorem same {α : Type} (x : Option (α × ℕ)) : Related k x x := by
  rcases x with _ | ⟨x, t⟩
  · trivial
  · exact ⟨rfl, (show t ≤ 16*t by omega).trans (basic k t)⟩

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

def scan (k : ℕ) (xs : Bits) (h : PackedLeaf.Valid k xs) :=
  some (FrameReturn.scan k xs h)

theorem scaled {k : ℕ} (xs : Bits) (h : PackedLeaf.Valid k xs) :
    Related k (scan k xs h) (FrameCursor.scan k xs h) := by
  obtain ⟨rs, rfl⟩ := h
  obtain ⟨u, he, hb⟩ := ReplaySpace.scaled rs ⟨rs, rfl⟩
  rw [he]
  exact ⟨FrameReturn.same _, scan_bound _ hb⟩

end FlatnessBits.SharedMarkerSearch

namespace FlatnessBits.SharedMarkerSearch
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
    let w := FrameReturn.point k v bs (hl bs t e)
    some (.inl w.1, t+w.2)
  | some (true, bs, t) => (branch k v h bs).map fun y ↦ (y.1, t+y.2)

theorem dispatch_cost (v : View) (h : Active k v) (xs : Bits) (hl : Legal k v xs) :
    Related k (dispatch k v h xs hl) (FrameCursor.dispatch k v h xs hl) := by
  rw [dispatch, FrameCursor.dispatch]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · exact same _
  · rename_i bs t
    obtain ⟨heq, hb⟩ := SharedMarkerSearch.point_cost k v bs (hl bs t he)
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

end FlatnessBits.SharedMarkerSearch

namespace FlatnessBits.SharedMarkerSearch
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

end FlatnessBits.SharedMarkerSearch

namespace FlatnessBits.SharedMarkerSearch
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

end FlatnessBits.SharedMarkerSearch

namespace FlatnessBits.SharedMarkerSearch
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

end FlatnessBits.SharedMarkerSearch

namespace FlatnessBits.SharedMarkerSearch
open SystemReader Polynomial
open FrameEntry (shorten start_tag input initial)

/-- The initial batch and all later batches send the output of the path
machine through shared marker allocation and framed replay. The search bound covers the charged subtotals.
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
  obtain ⟨w, hw', hl, hv'⟩ := SharedMarkerSearch.realize hv (initial (seed_good s a ha hj))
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

end FlatnessBits.SharedMarkerSearch

namespace FlatnessBits.MarkerStart
open SharedMarkers Binary LiftPath
variable {k n : ℕ}

/-- Each dimension increase writes an i-by-(i-1) matrix and i offsets.
The final point contributes k coordinates. -/
def squares : ℕ → ℕ
  | 0 => 0
  | n+1 => squares n + (n+1)^2

theorem rows {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) :
    ((List.ofFn (fun i ↦ D i)).flatMap List.ofFn).length = m*n := by
  have size (xs : List (Fin n → ℤ)) : (xs.flatMap List.ofFn).length = xs.length*n := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_ofFn, ih, List.length_cons, Nat.succ_mul]
      omega
  rw [size, List.length_ofFn]

theorem count (p : LiftPath.Path k n) (z : Fin k → ℤ) :
    (entries p z).length + squares k = squares n+k := by
  induction p with
  | stop => simp [entries, QueuePathWriter.fields, Nat.add_comm]
  | @step i D o p ih =>
    simp only [entries, QueuePathWriter.fields, List.length_append, rows, List.length_ofFn] at ih ⊢
    rw [squares, show (i+1)^2=(i+1)*i+(i+1) by ring]
    omega

theorem emitted_size (w : ℕ) (zs : List ℤ) :
    (output w zs).length = (2*w+1)*zs.length := by
  induction zs with
  | nil => simp [output]
  | cons z zs ih =>
    rw [show output w (z::zs) = frame (word w z) ++ output w zs from rfl,
      List.length_append, SystemFrames.frame_length, word_length, ih, List.length_cons, Nat.mul_succ]
    omega

/-- A left inverse used only in the specification. It sees the framed
output, with neither the original signs nor a supplied word width. -/
def inspect : ℕ → Bits → Option (List ℤ × Bits)
  | 0, bs => some ([], bs)
  | n+1, bs => do
    let (u, tail, _) ← QueueUnpack.payload bs
    let (zs, s) ← inspect n tail
    return (decode u :: zs, s)

theorem recovery (w : ℕ) (zs : List ℤ) (tail : Bits) (hw : (input zs).length ≤ w) :
    inspect zs.length (output w zs ++ tail) = some (zs, tail) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [SharedMarkers.length] at hw
    have h : EncodingSize.integer z ≤ w := by rw [EncodingSize.integer_eq];omega
    rw [List.length_cons, inspect, show output w (z::zs) = frame (word w z) ++ output w zs from rfl,
      List.append_assoc, QueueUnpack.raw]
    simp only [Option.bind_eq_bind, Option.bind_some, ih (by omega), decode_word w z h, Option.pure_def]

theorem layout (p : LiftPath.Path k n) (z : Fin k → ℤ)
    (h : ReplayPack.Valid k n (ReplayWords.input p z)) :
    let xs := ReplayWords.input p z
    let v := emit k n xs h
    let m := squares n+k-squares k
    v.1.length = (2*(n.factorial*xs.length)+1)*m ∧
      inspect m v.1 = some (entries p z, []) := by
  have hn := count p z
  have hw : (input (entries p z)).length ≤ n.factorial*(ReplayWords.input p z).length := by
    rw [encoded]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
  have he := recovery _ _ [] hw
  rw [List.append_nil] at he
  simp only [emitted, show squares n+k-squares k = (entries p z).length by omega,
    emitted_size, he, and_self]

theorem deadline (j : ℕ) (hj : 0 < j) (zs : List ℤ) (fuel : ℕ) :
    run (program j) (input zs) fuel =
      if elapsed j zs ≤ fuel then some (output (j*(input zs).length) zs, elapsed j zs)
      else none := by
  have he := execution j hj zs
  split
  · exact run_mono he (by assumption)
  · cases h : run (program j) (input zs) fuel with
    | none => rfl
    | some a =>
      obtain ⟨v, c⟩ := a
      have hc := (cost_bounds h).2.1
      have ht := (Prod.mk.inj (run_unique h he)).2
      omega

end FlatnessBits.MarkerStart

namespace FlatnessBits.SharedMarkerSearch
open SystemReader
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- Only the instruction subtotal is allowed to change. -/
theorem same_output :
    let h : MarkerHeader.Encoded n (system A b) := ⟨⟨m, n, A, b⟩, rfl, le_rfl⟩
    (solve n (system A b) h).map Prod.fst = (RawSearch.solve n (system A b) h).map Prod.fst := by
  obtain ⟨_, hf⟩ := certified n
  obtain ⟨_, hg⟩ := RawSearch.certified n
  obtain ⟨x, t, u, hx, hu, _⟩ := hf A b
  obtain ⟨y, s, v, hy, hv, _⟩ := hg A b
  have he := (Prod.mk.inj (Option.some.inj (hu.symm.trans hv))).1
  simp only [hx, hy, Option.map_some, he]

theorem negative_iff :
    (∃ t, solve n (system A b) ⟨⟨m, n, A, b⟩, rfl, le_rfl⟩ = some ([true], t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) := by
  obtain ⟨_, hp⟩ := certified n
  obtain ⟨a, t, _, ht, _, ha, _⟩ := hp A b
  cases a with
  | none => exact iff_of_true ⟨t, ht⟩ ha
  | some x =>
    have hf : contains_integral_point (rational_matrix_polyhedron A b) :=
      contains_integral_point_iff.mpr ⟨x, ha⟩
    simp [ht, TapeReplay.encode, hf]

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, solve n (system A b) ⟨⟨m, n, A, b⟩, rfl, le_rfl⟩ = some (false :: vector z, t) := by
  obtain ⟨_, hp⟩ := certified n
  obtain ⟨a, t, _, ht, _, ha, _⟩ := hp A b
  cases a with
  | none => exact ((negative_iff A b).mp ⟨t, ht⟩ hf).elim
  | some x =>
    refine ⟨x, ⟨ha, t, ht⟩, ?_⟩
    rintro z ⟨_, u, hu⟩
    exact vector_injective (List.cons.inj (Prod.mk.inj (Option.some.inj
      (hu.symm.trans ht))).1).2

end FlatnessBits.SharedMarkerSearch

namespace FlatnessBits.MarkerStart
open SharedMarkers

/-- Each field contributes its true magnitude bit length, including
zero when the integer itself is zero. -/
def digits (zs : List ℤ) := (zs.map fun z ↦ z.natAbs.size).sum
def squareDigits (zs : List ℤ) := (zs.map fun z ↦ z.natAbs.size^2).sum

theorem tally (w : ℕ) (zs : List ℤ) :
    charge w zs = 2*squareDigits zs+4*digits zs+(6*w+6)*zs.length := by
  induction zs with
  | nil => simp [charge,squareDigits,digits]
  | cons z zs ih =>
    rw [charge,ih,fieldCost]
    simp only [squareDigits,digits,List.map_cons,List.sum_cons,List.length_cons]
    ring

theorem flat_time (j : ℕ) (zs : List ℤ) :
    let l := (input zs).length
    elapsed j zs = 2*j*l^2+(8+3*j)*l+6+
      (2*squareDigits zs+4*digits zs+(6*(j*l)+6)*zs.length) := by
  simp only [elapsed,tally,setup,restoreCost]
  ring

end FlatnessBits.MarkerStart

namespace FlatnessBits.FramedReplay
open LiftPath ReplayWords Binary MarkerStart
variable {k n : ℕ}

/-- The number of matrix entries between dimensions k and n is
products n minus products k. Offsets and the point only add fields. -/
def products : ℕ → ℕ
  | 0 => 0
  | n+1 => products n+(n+1)*n

theorem arithmetic (p : LiftPath.Path k n) (z : Fin k → ℤ) (r : Bits) :
    cost r p = (entries p z).length*price r + (products n-products k)*termCost r.length := by
  induction p with
  | stop => simp [cost,entries,QueuePathWriter.fields]
  | @step i D o p ih =>
    have hm : ∀ i, k ≤ i → products k ≤ products i := by
      intro q h
      induction h with
      | refl => exact le_rfl
      | step _ h => rw [products];exact h.trans (Nat.le_add_right _ _)
    have hc := hm i p.dimension
    rw [cost,ih,products,
      show products i+(i+1)*i-products k=products i-products k+(i+1)*i by omega]
    simp only [entries,QueuePathWriter.fields,List.length_append,rows,List.length_ofFn,affineCost]
    ring

/-- Closed cost of reading a complete affine path and evaluating it in
two's complement, before the signed result is converted back to integers.
The sizes on the right appear in the proof only. -/
theorem profile (p : LiftPath.Path k n) (z : Fin k → ℤ)
    (h : ReplayPack.Valid k n (input p z)) :
    let xs := input p z
    let zs := entries p z
    let l := xs.length
    let w := n.factorial*l
    let m := squares n+k-squares k
    (fetch k n xs h).2 =
      2*n.factorial*l^2+(8+3*n.factorial)*l+8+
      2*squareDigits zs+4*digits zs+(9*w+8)*m+
      (products n-products k)*termCost w := by
  have hn : (entries p z).length = squares n+k-squares k := by
    have := count p z
    omega
  simp only [fetched,flat_time,encoded,arithmetic p z,price,ReplaySpace.width,hn]
  ring

end FlatnessBits.FramedReplay
