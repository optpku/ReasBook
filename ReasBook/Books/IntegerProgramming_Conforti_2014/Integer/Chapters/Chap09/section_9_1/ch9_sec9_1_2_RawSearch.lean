/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LoadedReplay

namespace FlatnessBits.ReplaySpace
open PathCursor (View)

theorem slice_cost {n k : ℕ} {xs bs : Bits} (h : PathSlice.Valid n k xs bs) :
    let x := PathSlice.assemble n k xs bs (PathSlice.starts h)
    2*x.1.length ≤ x.2 := by
  obtain ⟨p,tail,z,rfl,rfl⟩ := h
  rw [PathSlice.assembled]
  dsimp only
  omega

def point (k : ℕ) (v : View) (bs : Bits) (h : PathSlice.Valid v.body.width k v.raw bs) :=
  let x := PathSlice.assemble v.body.width k v.raw bs (PathSlice.starts h)
  let a := replay v.body.width k x.1 (PathSlice.legal h)
  let b := RoutineRun.attach [false] a.1
  (b.1,x.2+a.2+b.2)

theorem point_cost (k : ℕ) (v : View) (bs : Bits)
    (h : PathSlice.Valid v.body.width k v.raw bs) :
    let a := point k v bs h
    let b := PathCursor.point k v bs h
    a.1 = b.1 ∧ a.2 ≤ 3*b.2 := by
  let x := PathSlice.assemble v.body.width k v.raw bs (PathSlice.starts h)
  have hm := overhead k x.1.length
  have hl := slice_cost h
  obtain ⟨he,ht⟩ := comparison (PathSlice.legal h)
  simp only [point,PathCursor.point,PathSlice.replay,he]
  unfold setupCost at hm
  unfold x at hm
  exact ⟨True.intro,by omega⟩

end FlatnessBits.ReplaySpace

namespace FlatnessBits.LoadedReplay
open PathCursor (View)

def point (k : ℕ) (v : View) (bs : Bits) (h : PathSlice.Valid v.body.width k v.raw bs) :=
  let x := PathSlice.assemble v.body.width k v.raw bs (PathSlice.starts h)
  let a := replay v.body.width k x.1 (PathSlice.legal h)
  let b := RoutineRun.attach [false] a.1
  (b.1,x.2+a.2+b.2)

theorem point_comparison (k : ℕ) (v : View) (bs : Bits)
    (h : PathSlice.Valid v.body.width k v.raw bs) :
    let a := point k v bs h
    let b := ReplaySpace.point k v bs h
    a.1 = b.1 ∧ b.2 ≤ a.2 ∧ a.2 ≤ 4*b.2 := by
  obtain ⟨he,hl,hb⟩ := comparison (PathSlice.legal h)
  simp only [point,ReplaySpace.point,he]
  exact ⟨True.intro,by omega,by omega⟩

theorem point_cost (k : ℕ) (v : View) (bs : Bits)
    (h : PathSlice.Valid v.body.width k v.raw bs) :
    let a := point k v bs h
    let b := PathCursor.point k v bs h
    a.1 = b.1 ∧ a.2 ≤ 12*b.2 := by
  obtain ⟨he,_,hb⟩ := point_comparison k v bs h
  obtain ⟨hx,ht⟩ := ReplaySpace.point_cost k v bs h
  exact ⟨he.trans hx,by omega⟩

end FlatnessBits.LoadedReplay

namespace FlatnessBits.RawSearch

/-- Same result on both sides, with a uniform comparison of instruction counts. -/
def Related {α : Type} : Option (α × ℕ) → Option (α × ℕ) → Prop
  | none,none => True
  | some (x,t),some (y,u) => x=y ∧ t ≤ 16*u
  | _,_ => False

theorem same {α : Type} (x : Option (α × ℕ)) : Related x x := by
  rcases x with _ | ⟨x,t⟩
  · trivial
  · exact ⟨rfl,by omega⟩

theorem shift {α β : Type} {a b : Option (α × ℕ)} (h : Related a b) (f : α → β) (u : ℕ) :
    Related (a.map fun x ↦ (f x.1,u+x.2)) (b.map fun x ↦ (f x.1,u+x.2)) := by
  rcases a with _ | ⟨x,t⟩ <;> rcases b with _ | ⟨y,v⟩ <;>
    simp only [Option.map_none,Option.map_some,Related] at h ⊢
  exact ⟨congrArg f h.1,by omega⟩

theorem paid {α : Type} {a b : Option (α × ℕ)} {x : α} {t : ℕ} (h : Related a b)
    (he : a = some (x,t)) : ∃ u, b = some (x,u) ∧ t ≤ 16*u := by
  subst a
  rcases b with _ | ⟨y,u⟩
  · exact False.elim h
  · exact ⟨u,by rw [show x = y from h.1],h.2⟩

theorem transfer {α : Type} {a b : Option (α × ℕ)} {x : α} {t : ℕ} (h : Related a b)
    (he : b = some (x,t)) : ∃ u, a = some (x,u) ∧ u ≤ 16*t := by
  subst b
  rcases a with _ | ⟨y,u⟩
  · exact False.elim h
  · exact ⟨u,by rw [show y = x from h.1],h.2⟩

def scan (k : ℕ) (xs : Bits) (h : PackedLeaf.Valid k xs) :=
  some (LoadedReplay.scan k xs h)

theorem scaled {k : ℕ} (xs : Bits) (h : PackedLeaf.Valid k xs) :
    Related (scan k xs h) (FrameCursor.scan k xs h) := by
  obtain ⟨rs,rfl⟩ := h
  obtain ⟨u,he,hb⟩ := LoadedReplay.scaled rs ⟨rs,rfl⟩
  rw [he]
  exact ⟨rfl,hb⟩

end FlatnessBits.RawSearch

namespace FlatnessBits.RawSearch
open LiftPath BranchTape SystemReader
open PathCursor (Active View answer point Legal legal body_ok prefix_ok)
variable {k : ℕ}

def batch (k : ℕ) (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :=
  let a := PathCursor.emit k s xs h rs
  (scan k a.1 (PathCursor.valid s xs h rs)).map fun b ↦ (PackedLeaf.package a.1 b.1,a.2+b.2)

theorem batch_cost (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :
    Related (batch k s xs h rs) (FrameCursor.batch k s xs h rs) :=
  shift (scaled _ (PathCursor.valid s xs h rs)) (PackedLeaf.package _) _

def direction (k : ℕ) (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw)
    (xs : Bits) : Option (Sum Bits Bits × ℕ) := do
  let (d,tail,u) ← ReadSystem.many CompactSigned.int s.n xs
  let v ← TagReader.finish tail
  let (rs,t) ← PathCarry.children s d
  return ← (batch k s raw h rs).map fun z ↦ (z.1,u+v+t+z.2)

theorem direction_cost (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw) (xs : Bits) :
    Related (direction k s raw h xs) (FrameCursor.direction k s raw h xs) := by
  rw [direction,FrameCursor.direction]
  rcases ReadSystem.many CompactSigned.int s.n xs with _ | ⟨d,tail,u⟩
  · exact same none
  simp only [Option.bind_eq_bind,Option.bind_some]
  cases TagReader.finish tail with
  | none => exact same none
  | some v =>
    simp only [Option.bind_some]
    rcases PathCarry.children s d with _ | ⟨rs,t⟩
    · exact same none
    simp only [Option.bind_some]
    have e := shift (batch_cost s raw h rs) id (u+v+t)
    cases ha : batch k s raw h rs <;> cases hb : FrameCursor.batch k s raw h rs <;>
      simp only [ha,hb,Option.map_none,Option.map_some,Option.bind_none,Option.bind_some,
        Option.pure_def,id_eq] at e ⊢ <;> exact e

def branch (k : ℕ) (v : View) (h : Active k v) (xs : Bits) :=
  direction k (FieldSystem.pack v.body (body_ok h)) v.raw (prefix_ok h) xs

def dispatch (k : ℕ) (v : View) (h : Active k v) (xs : Bits) (hl : Legal k v xs) :
    Option (Sum Bits Bits × ℕ) :=
  match e : TagReader.tag xs with
  | none => none
  | some (false,bs,t) =>
    let w := LoadedReplay.point k v bs (hl bs t e)
    some (.inl w.1,t+w.2)
  | some (true,bs,t) => (branch k v h bs).map fun y ↦ (y.1,t+y.2)

theorem dispatch_cost (v : View) (h : Active k v) (xs : Bits) (hl : Legal k v xs) :
    Related (dispatch k v h xs hl) (FrameCursor.dispatch k v h xs hl) := by
  rw [dispatch,FrameCursor.dispatch]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · exact same _
  · rename_i bs t
    obtain ⟨heq,hb⟩ := LoadedReplay.point_cost k v bs (hl bs t he)
    exact ⟨congrArg Sum.inl heq,by omega⟩
  · exact shift (direction_cost _ _ (prefix_ok h) _) id _

def visit (k : ℕ) (v : View) (h : Active k v) : Option (Sum Bits Bits × ℕ) :=
  match e : answer k v h with
  | none => none
  | some (xs,t) => (dispatch k v h xs (legal h e)).map fun a ↦ (a.1,t+a.2)

theorem visit_cost (v : View) (h : Active k v) :
    Related (visit k v h) (FrameCursor.visit k v h) := by
  rw [visit,FrameCursor.visit]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · exact same _
  · exact shift (dispatch_cost _ h _ (legal h he)) id _

end FlatnessBits.RawSearch

namespace FlatnessBits.RawSearch
open FrameCursor (active Good)
open MarkerQueue (Packet Live)
open PathCursor (View)
open BatchLoop (Action)
variable {k : ℕ}

theorem live_next {v : View} {tail ts : Bits} {t : ℕ} (h : Good k v tail)
    (he : visit k v (active h) = some (.inr ts,t)) :
    Live k (WireJoin.push ts tail).1 := by
  obtain ⟨u,hu,_⟩ := paid (visit_cost v _) he
  exact FrameCursor.live_next h hu

def move (k : ℕ) (v : View) (tail : Bits) (i : ℕ) (h : Good k v tail) :
    Option (Action k × ℕ) :=
  match hu : visit k v (active h) with
  | none => none
  | some (.inl z,t) => some (.found z,i+t)
  | some (.inr ts,t) =>
    let w := WireJoin.push ts tail
    some (.next ⟨w.1,live_next h hu⟩,i+t+w.2)

theorem move_cost (k : ℕ) (v : View) (tail : Bits) (i : ℕ) (h : Good k v tail) :
    Related (move k v tail i h) (FrameCursor.move k v tail i h) := by
  have hv := visit_cost v (active h)
  rw [move,FrameCursor.move]
  split <;> rename_i ha <;> split <;> rename_i hb <;> rw [ha,hb] at hv <;>
    simp only [Related,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,false_and] at hv ⊢
  all_goals obtain ⟨rfl,ht⟩ := hv;exact ⟨rfl,by omega⟩

def step (p : Packet k) (hn : p.val ≠ []) :=
  let a := FrameCursor.read k p.val (FrameCursor.present hn)
  move k a.1 a.2.1 a.2.2 (FrameCursor.head p hn)

theorem step_cost (p : Packet k) (hn : p.val ≠ []) :
    Related (step p hn) (FrameCursor.step p hn) :=
  move_cost _ _ _ _ (FrameCursor.head p hn)

end FlatnessBits.RawSearch

namespace FlatnessBits.RawSearch
open FrameGate (Valid)
open FrameEntry (packet gate valid state present Steps returns initial input)
open BatchLoop (Action)
open SystemReader LiftPath BranchTape
variable {k : ℕ}

theorem smaller {b : Bool} {ys : Bits} (h : Valid k (b::ys))
    (he : (gate b ys).1.pc ≠ 8) {a : Action k} {u : ℕ}
    (hs : step (packet h he) (present h he) = some (a,u)) :
    FrameGate.rank _ (valid a) < FrameGate.rank _ h := by
  obtain ⟨_,hh,_⟩ := paid (step_cost _ _) hs
  exact FrameEntry.smaller h he hh

def loop (k : ℕ) (b : Bool) (ys : Bits) (h : Valid k (b::ys)) : Option (Bits × ℕ) :=
  let g := gate b ys
  if he : g.1.pc = 8 then
    some (g.1.written.reverse,g.2)
  else
    match _hs : step (packet h he) (present h he) with
    | none => none
    | some (a,u) =>
      (loop k (state a).1 (state a).2 (valid a)).map fun z ↦ (z.1,g.2+u+z.2)
termination_by FrameGate.rank _ h
decreasing_by exact smaller h he _hs

theorem realize {t n : ℕ} {b : Bool} {ys bs : Bits} (hh : Steps k b ys bs t n)
    (h : Valid k (b::ys)) :
    ∃ v, loop k b ys h = some (bs,v) ∧ bs.length < v ∧ v ≤ 16*t := by
  induction hh with
  | done b ys bs v he =>
    have eq := returns he
    have hs : bs.length < v := FrameEntry.writes (Steps.done (k:=k) b ys bs v he)
    rw [loop,dif_pos (by rw [eq]),eq,List.reverse_reverse]
    exact ⟨v,rfl,hs,by omega⟩
  | next b ys p hn a i u bs t n hr hs _ ih =>
    have eq := returns hr
    have he : (gate b ys).1.pc ≠ 8 := by rw [eq];exact (by decide : (9:ℕ) ≠ 8)
    have ep : packet h he = p := Subtype.ext (by change (gate b ys).1.left = _;rw [eq])
    obtain ⟨j,hj,hb⟩ := transfer (step_cost p hn) hs
    have hc : step (packet h he) (present h he) = some (a,j) := by
      subst p
      exact hj
    obtain ⟨v,hv,hl,hu⟩ := ih (valid a)
    rw [loop,dif_neg he]
    split <;> rename_i e <;> rw [hc] at e <;> cases e
    rw [hv,eq]
    exact ⟨i+j+v,rfl,by omega,by omega⟩

end FlatnessBits.RawSearch

namespace FlatnessBits.RawSearch
open SystemReader LiftPath BranchTape
open FrameEntry (input initial)
variable {k : ℕ}

def seed (rs : Queue k) : Option (Sum Bits Bits × ℕ) :=
  let a := WireWriter.collect WireWriter.item rs
  (scan k a.1 (by
    obtain ⟨t,ht,_⟩ := QueueOutput.certified rs
    refine ⟨rs,?_⟩
    unfold QueueOutput.emit at ht
    simp only [a,WireWriter.collect_eq,WireWriter.item_eq,ht])).map
    fun b ↦ (PackedLeaf.package a.1 b.1,a.2+b.2)

theorem seed_cost (rs : Queue k) : Related (seed rs) (FrameCursor.seed rs) := by
  unfold seed FrameCursor.seed
  exact shift (scaled _ _) (PackedLeaf.package _) _

theorem seed_good (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a)
    {y : Sum Bits Bits} {t : ℕ} (he : seed a.toList = some (y,t)) : WireStart.Good s.n y := by
  obtain ⟨u,hu,_⟩ := paid (seed_cost _) he
  exact FrameCursor.seed_good s a ha hu

def resume (s : Input) (a : LiftPath.Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a) : Option (Bits × ℕ) :=
  match he : seed a.toList with
  | none => none
  | some (y,t) =>
    (loop s.n (input y).1 (input y).2 (initial (seed_good s a ha he))).map
      fun z ↦ (z.1,t+z.2)

def start (s : Input) (xs : Bits) (h : xs = s.encode) : Option (Bits × ℕ) :=
  match he : DirectInitial.initial s.A s.b xs h with
  | none => none
  | some (a,t) => (resume s a (WireStart.legal s xs h he)).map fun v ↦ (v.1,t+v.2)

def solve (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) :=
  let z := DirectHeader.systemInput k xs h
  (start z.1 xs (by
    obtain ⟨s,rfl,hs⟩ := h
    simp only [z,DirectHeader.decoded s k hs])).map (fun a ↦ (a.1,z.2+a.2))

theorem written (s : Input) (hs : s.n ≤ k) {a : Answer s.n} {t v : ℕ} {bs : Bits}
    (h : DirectInitial.initial s.A s.b s.encode rfl = some (a,t))
    (hv : resume s a (WireStart.legal _ _ _ h) = some (bs,v)) :
    solve k s.encode ⟨s,rfl,hs⟩ = some (bs,MarkerHeader.cost s+(t+v)) := by
  simp only [solve,DirectHeader.decoded s k hs]
  rw [start]
  split <;> rename_i he <;> rw [h] at he <;> cases he
  rw [hv]
  rfl

end FlatnessBits.RawSearch

namespace FlatnessBits.RawSearch
open SystemReader Polynomial
open FrameEntry (shorten start_tag input initial)

/-- The initial batch and all later batches send the output of the path
machine through workspace allocation to replay, including per-field reloads. The search bound covers the charged subtotals.
The path machine has its own instruction bound in RawRecord.path_produces. -/
theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z w q,
    solve k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode z,w) ∧
    FrameEntry.solve k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode z,q) ∧
    TapeEnd.valid A b z ∧ (system A b).length + (TapeReplay.encode z).length < w ∧
    w ≤ 16*q ∧ w + (TapeReplay.encode z).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨f,hf⟩ := FrameGate.checked k
  refine ⟨16*f,?_⟩
  intro m A b
  obtain ⟨z,a,d,y,u,xs,i,t,zs,c,hd,hu,hm,hw,_,_,hz,_,hb⟩ := hf A b
  obtain ⟨v,n,hv,eq,hn⟩ := shorten (start_tag hm) hw
  let s : Input := ⟨m,k,A,b⟩
  have ha := WireStart.legal s s.encode rfl hd
  have hold : FrameEntry.resume s a ha = some (TapeReplay.encode z,u+v) := by
    rw [FrameEntry.resume]
    split <;> rename_i he <;> rw [hu] at he <;> cases he
    rw [FrameEntry.realize hv];rfl
  obtain ⟨j,hj,hju⟩ := transfer (seed_cost _) hu
  obtain ⟨w,hw',hl,hv'⟩ := RawSearch.realize hv (initial (seed_good s a ha hj))
  have hr : resume s a ha = some (TapeReplay.encode z,j+w) := by
    rw [resume]
    split <;> rename_i he <;> rw [hj] at he <;> cases he
    rw [hw'];rfl
  have hp : (system A b).length < MarkerHeader.cost s := PackedLeaf.system_paid s
  change MarkerHeader.cost s + _ + _ ≤ _ at hb
  refine ⟨z,_,_,written s le_rfl hd hr,FrameEntry.written s le_rfl hd hold,hz,by omega,by omega,?_⟩
  rw [eval_mul,eval_ofNat]
  omega

end FlatnessBits.RawSearch

namespace FlatnessBits.RawRecord
open Polynomial BranchTape ResidualStorage
variable {k : ℕ}

noncomputable def reply (k : ℕ) : Polynomial ℕ :=
  4*X+4+ReplayPack.budget k

noncomputable def limit (k : ℕ) : Polynomial ℕ :=
  (16*X+3)+(4*reply k+4)

theorem recover_cost (ys : Bits) (h : PathSlice.Valid 0 k ys []) :
    (recover k ys h).1.length < (recover k ys h).2 ∧
    (recover k ys h).2 + (recover k ys h).1.length ≤ 4*(reply k).eval ys.length+4 := by
  obtain ⟨p,tail,z,rfl,hz⟩ := h
  have hv : PathSlice.Valid 0 k (ResidualPath.encode p ++ tail) [] := ⟨p,tail,z,rfl,hz⟩
  obtain ⟨t,he,ho,hc⟩ := PathSlice.certified p tail z ⟨p,tail,z,rfl,rfl⟩
  have ht : PathSlice.replay 0 k (ResidualPath.encode p ++ tail) [] hv =
      (vector (p.apply z),t) := by
    have aux : ∀ (bs : Bits), bs = vector z → ∀ hh : PathSlice.Valid 0 k
        (ResidualPath.encode p ++ tail) bs, PathSlice.replay 0 k (ResidualPath.encode p ++ tail)
        bs hh = (vector (p.apply z),t) := by
      rintro _ rfl _;exact he
    exact aux [] hz hv
  have hl : (ReplayWords.input p z).length ≤ (ResidualPath.encode p ++ tail).length := by
    rw [ReplayWords.input,← hz,List.length_append,List.length_append,List.length_nil];omega
  have hb : t ≤ (reply k).eval (ResidualPath.encode p ++ tail).length :=
    hc.trans (evalMono _ hl)
  rw [List.length_append] at hb
  simp only [recover,ht,RoutineRun.attached,List.length_append,List.length_cons,List.length_nil]
  omega

theorem local_bound (rs : Queue k) (h : PackedLeaf.Valid k (encode rs)) :
    let a := scan k (encode rs) h
    a.1.elim 0 List.length < a.2 ∧
    a.2 + a.1.elim 0 List.length ≤ (limit k).eval (encode rs).length := by
  obtain ⟨t,he,hl,hb⟩ := extracted rs h
  simp only [limit,eval_add,eval_mul,eval_ofNat,eval_X]
  cases hx : locate rs with
  | none =>
    rw [hx] at he hl hb
    rw [absent he]
    simp only [Option.getD_none,List.length_nil,Option.elim_none] at hl hb ⊢
    omega
  | some ys =>
    rw [hx] at he hl hb
    simp only [Option.getD_some] at hl hb
    have hs : ys.length ≤ (encode rs).length := by omega
    have hmono := evalMono (reply k) hs
    have hr := recover_cost ys (path_ok he)
    rw [found he]
    simp only [Option.elim_some]
    omega

/-- No feasibility hypothesis is needed to compare the two executions. -/
theorem correspondence (rs : Queue k) (h : PackedLeaf.Valid k (encode rs)) :
    ∃ z u t, FrontierFinish.run rs = some (z,u) ∧
      scan k (encode rs) h = (z.map PackedLeaf.tag,t) ∧
      t + (z.map PackedLeaf.tag).elim 0 List.length ≤ (limit k).eval (encode rs).length := by
  obtain ⟨z,u,t,hr,hs,_⟩ := FrameCursor.scan_cost rs h
  obtain ⟨v,hv,_⟩ := comparison rs h
  have he := (Prod.mk.inj (Option.some.inj (hv.symm.trans hs))).1
  have hb := (local_bound rs h).2
  rw [he] at hb
  exact ⟨z,u,_,hr,Prod.ext he rfl,hb⟩

theorem feasible (rs : Queue k) (hr : ∀ r ∈ rs, r.ready)
    (h : PackedLeaf.Valid k (encode rs)) :
    ∃ z t, scan k (encode rs) h = (z.map PackedLeaf.tag,t) ∧
      (match z with
       | none => ∀ r ∈ rs, 0 < r.s.n
       | some x => x ∈ FrontierFinish.region rs) ∧
      t + (z.map PackedLeaf.tag).elim 0 List.length ≤ (limit k).eval (encode rs).length := by
  obtain ⟨_,hf⟩ := FrontierFinish.certified k
  obtain ⟨z,u,he,hz,_⟩ := hf rs hr
  obtain ⟨y,v,t,hy,ht,hb⟩ := correspondence rs h
  rw [he] at hy
  cases hy
  exact ⟨_,_,ht,hz,hb⟩

end FlatnessBits.RawRecord

namespace FlatnessBits.RawRecord
open BranchTape ResidualStorage LiftPath
variable {k : ℕ}

/-- The detector works on the ordinary input stack. A negative result
rules out zero-dimensional leaves anywhere in the queue. -/
theorem detects (rs : Queue k) :
    (detector k).Produces (encode rs) [true] ↔ ∃ r ∈ rs, r.s.n = 0 := by
  obtain ⟨t,ht,_⟩ := bit rs
  rw [← exists_leaf]
  constructor
  · rintro ⟨u,hu⟩
    exact (List.cons.inj (Prod.mk.inj (run_unique ht hu)).1).1
  · intro he
    rw [he] at ht
    exact ⟨t,ht⟩

theorem no_leaf (rs : Queue k) :
    (detector k).Produces (encode rs) [false] ↔ ∀ r ∈ rs, 0 < r.s.n := by
  obtain ⟨t,ht,_⟩ := bit rs
  have h : (locate rs).isSome = false ↔ ∀ r ∈ rs, 0 < r.s.n := by
    simp only [← Bool.not_eq_true,exists_leaf,not_exists,not_and,Nat.pos_iff_ne_zero]
  rw [← h]
  constructor
  · rintro ⟨u,hu⟩
    exact (List.cons.inj (Prod.mk.inj (run_unique ht hu)).1).1
  · intro he
    rw [he] at ht
    exact ⟨t,ht⟩

/-- The measured cost through a fixed first leaf is independent of the
remaining records, even when the latter include further leaves. -/
theorem first_leaf (before : Queue k) (r : Residual k)
    (hp : ∀ p ∈ before, 0 < p.s.n) (hz : r.s.n = 0) :
    ∃ t, t ≤ 16*((encode before).length+r.s.encode.length)+2 ∧
      ∀ after : Queue k, search k (encode (before ++ r::after)) t =
        some ([true],Retained.left r (encode after),t) := by
  induction before with
  | nil =>
    obtain ⟨t,ht,_,hb⟩ := hit r hz
    exact ⟨t,by simpa [encode] using hb,fun after ↦ ht _⟩
  | cons p ps ih =>
    have hn := hp p List.mem_cons_self
    obtain ⟨u,hu,hy⟩ := ih (fun v hv ↦ hp v (List.mem_cons_of_mem p hv))
    obtain ⟨t,ht,_,hb⟩ := discard_record p (Nat.ne_of_gt hn)
    refine ⟨u+t,?_,fun after ↦ ht _ (keep _) (hy after)⟩
    rw [show encode (p::ps) = record p ++ encode ps from rfl,List.length_append]
    omega

end FlatnessBits.RawRecord

namespace FlatnessBits.RawSearch
open SystemReader
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem negative_iff :
    (∃ t, solve n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some ([true],t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨a,t,_,ht,_,ha,_⟩ := hp A b
  cases a with
  | none => exact iff_of_true ⟨t,ht⟩ ha
  | some x =>
    have hf : contains_integral_point (rational_matrix_polyhedron A b) :=
      contains_integral_point_iff.mpr ⟨x,ha⟩
    simp [ht,TapeReplay.encode,hf]

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, solve n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some (false :: vector z,t) := by
  obtain ⟨_,hp⟩ := certified n
  obtain ⟨a,t,_,ht,_,ha,_⟩ := hp A b
  cases a with
  | none => exact ((negative_iff A b).mp ⟨t,ht⟩ hf).elim
  | some x =>
    refine ⟨x,⟨ha,t,ht⟩,?_⟩
    rintro z ⟨_,u,hu⟩
    exact vector_injective (List.cons.inj (Prod.mk.inj (Option.some.inj
      (hu.symm.trans ht))).1).2

end FlatnessBits.RawSearch

namespace FlatnessBits.ReplaySpace
open Polynomial PathCursor LiftPath

/-- Every affine lift of a point returned in a positive dimensional
subproblem has a common time for all unused frames and queue tails.
The bound only needs the path and point, including their signs. -/
theorem point_execution {k : ℕ} (r : Residual k) (z : Fin r.s.n → ℤ) :
    let bs := vector z
    let l := (ResidualPath.encode r.path).length+bs.length
    let out := PackedLeaf.tag (r.path.apply z)
    ∃ t, out.length < t ∧ t+out.length ≤ 4*l+4*(budget k).eval l+8 ∧
      ∀ (e : Option Bits) (tail : Bits),
        let v := view (replaceFrame r e) tail
        ∀ h : PathSlice.Valid v.body.width k v.raw bs, point k v bs h = (out,t) := by
  let xs := ReplayWords.input r.path z
  let u := vector (r.path.apply z)
  let a := 4*r.path.size+2*xs.length+4
  obtain ⟨i,hi,hl,hb⟩ := certified r.path z ⟨r.path,z,rfl⟩
  have eq : xs.length = (ResidualPath.encode r.path).length+(vector z).length :=
    List.length_append
  have hp := ResidualPath.length r.path
  change u.length < i at hl
  change i ≤ (budget k).eval xs.length at hb
  rw [eq] at hb
  refine ⟨a+i+(1+2*u.length+2),?_,?_,?_⟩
  · change (false::u).length < _
    rw [List.length_cons]
    omega
  · change _ + (false::u).length ≤ _
    rw [List.length_cons]
    unfold a
    omega
  intro e tail v h
  have transfer : ∀ x : Bits × ℕ, x = (xs,a) →
      ∀ hx : ReplayPack.Valid r.s.n k x.1,
      (let b := replay r.s.n k x.1 hx
       let c := RoutineRun.attach [false] b.1
       (c.1,x.2+b.2+c.2)) =
      (PackedLeaf.tag (r.path.apply z),a+i+(1+2*u.length+2)) := by
    rintro _ rfl _
    unfold xs
    simp only [hi,RoutineRun.attached]
    rfl
  exact transfer _ (PathSlice.assembled r.path (ResidualFrame.pack e ++ tail) z
    (PathSlice.starts h)) (PathSlice.legal h)

end FlatnessBits.ReplaySpace

namespace FlatnessBits.LoadedReplay
open LiftPath BranchTape ResidualStorage QueuePathWriter
open ReplaySpace (replaceFrame buffer)
open PathCursor (view)
variable {k n : ℕ}

/-- A specification of the additional instructions. Neither stage of
the reader has access to the list of mathematical values. -/
def overhead (p : LiftPath.Path n k) (z : Fin n → ℤ) :=
  FieldReload.ledger (buffer k (ReplayWords.input p z)) [] (fields p ++ List.ofFn z)

theorem hit_delta (p : LiftPath.Path n k) (hz : n = 0) :
    let ys := ResidualPath.encode p
    let h := DirectLeaf.args p hz
    (tagged k ys h).2 = (ReplaySpace.tagged k ys h).2 + overhead p 0 := by
  subst n
  suffices ∀ xs, xs = ReplayWords.input p 0 → ∀ h,
      (tagged k xs h).2 = (ReplaySpace.tagged k xs h).2 + overhead p 0 from
    this _ (DirectLeaf.empty_input p).symm _
  rintro _ rfl h
  simp only [tagged,ReplaySpace.tagged,(comparison h).1,exact_overhead p 0 h,overhead]
  omega

/-- One common pair of elapsed times for all frames and queue tails.
Only the first terminal record contributes a reload cost. -/
theorem first_exact (before : Queue k) (r : Residual k)
    (hp : ∀ p ∈ before, 0 < p.s.n) (hz : r.s.n = 0) :
    let z := PackedLeaf.tag (r.path.apply 0)
    ∃ t, ∀ (e : Option Bits) (after : Queue k)
        (h : PackedLeaf.Valid k (encode (before ++ replaceFrame r e::after))),
        ReplaySpace.scan k _ h = (some z,t) ∧
        scan k _ h = (some z,t+overhead r.path 0) := by
  obtain ⟨t,_,_,ho⟩ := ReplaySpace.first before r hp hz
  obtain ⟨i,_,he⟩ := ReplaySpace.prefix_only before r hp hz
  refine ⟨t,?_⟩
  intro e after h
  have hw : encode (before ++ replaceFrame r e::after) =
      encode before ++ (r.s.encode ++
        (ResidualPath.encode r.path ++ (ResidualFrame.pack e ++ encode after))) := by
    simp only [encode,List.flatMap_append,List.flatMap_cons,record,replaceFrame,List.append_assoc]
  have hg : DirectLeaf.read k _ h = (true::ResidualPath.encode r.path,i) := by
    apply TotalRun.agrees _ (f:=i)
    rw [hw]
    exact he _
  have hx := ho e after h
  have ans := congrArg Prod.fst hx
  refine ⟨hx,Prod.ext ((scan_cost h).1.trans ans) ?_⟩
  rw [ReplaySpace.from_read hg (DirectLeaf.args r.path hz)] at hx
  have ht := (Prod.mk.inj hx).2
  rw [at_leaf hg (DirectLeaf.args r.path hz)]
  simp only
  rw [hit_delta r.path hz,← Nat.add_assoc,ht]

theorem miss_exact (rs : Queue k) (hp : ∀ r ∈ rs, 0 < r.s.n)
    (h : PackedLeaf.Valid k (encode rs)) :
    scan k _ h = ReplaySpace.scan k _ h := by
  obtain ⟨t,_,hn⟩ := DirectLeaf.missed rs hp
  have hd : DirectLeaf.read k _ h = _ := TotalRun.agrees _ hn
  simp only [scan,ReplaySpace.scan]
  split <;> rename_i he <;> rw [hd,TagReader.tag_cons] at he <;> cases he
  split <;> rename_i hg <;> rw [hd,TagReader.tag_cons] at hg <;> cases hg
  rfl

theorem point_exact (r : Residual k) (z : Fin r.s.n → ℤ) :
    let out := PackedLeaf.tag (r.path.apply z)
    ∃ t, ∀ (e : Option Bits) (tail : Bits),
      let v := view (replaceFrame r e) tail
      ∀ h : PathSlice.Valid v.body.width k v.raw (vector z),
        ReplaySpace.point k v (vector z) h = (out,t) ∧
        point k v (vector z) h = (out,t+overhead r.path z) := by
  obtain ⟨t,_,_,ht⟩ := ReplaySpace.point_execution r z
  refine ⟨t,?_⟩
  intro e tail v h
  have hx := ht e tail h
  have ans := congrArg Prod.fst hx
  refine ⟨hx,Prod.ext ((point_comparison k v (vector z) h).1.trans ans) ?_⟩
  have transfer : ∀ x : Bits × ℕ, x.1 = ReplayWords.input r.path z →
      ∀ hy : ReplayPack.Valid r.s.n k x.1,
      (replay r.s.n k x.1 hy).2 = (ReplaySpace.replay r.s.n k x.1 hy).2 + overhead r.path z := by
    rintro ⟨xs,u⟩ he hy
    change xs = _ at he
    subst xs
    exact exact_overhead r.path z hy
  have he := transfer _ (congrArg Prod.fst (PathSlice.assembled r.path
    (ResidualFrame.pack e ++ tail) z (PathSlice.starts h))) (PathSlice.legal h)
  have ho := congrArg Prod.snd hx
  change (ReplaySpace.point k v (vector z) h).2 = t at ho
  let a := PathSlice.assemble v.body.width k v.raw (vector z) (PathSlice.starts h)
  change (replay v.body.width k a.1 (PathSlice.legal h)).2 =
    (ReplaySpace.replay v.body.width k a.1 (PathSlice.legal h)).2 + overhead r.path z at he
  unfold a at he
  simp only [point,ReplaySpace.point,(comparison (PathSlice.legal h)).1] at ho ⊢
  omega

end FlatnessBits.LoadedReplay
