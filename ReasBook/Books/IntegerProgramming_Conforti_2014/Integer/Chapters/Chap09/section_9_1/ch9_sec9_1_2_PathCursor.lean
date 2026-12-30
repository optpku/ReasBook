/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueTraffic

/-! Traverse signed fields to the next frame, without constructing
integer coefficients or a typed chain of substitutions. -/
namespace FlatnessBits.PathCursor
open LiftPath ResidualStorage SystemReader
variable {k n : ℕ}

def skip : ℕ → Bits → Option (Bits × ℕ)
  | 0,xs => some (xs,0)
  | i+1,xs => do
    let (_,ys,t) ← DirectPath.signed xs
    let (zs,u) ← skip i ys
    return (zs,t+u)

theorem field (a : ℤ) (xs : Bits) :
    ∃ w, DirectPath.signed (integer a ++ xs) = some (w,xs,3*a.natAbs.size+4) := by
  have h := ReadDigits.int_spec a xs
  rw [← DirectPath.int_eq,DirectPath.int] at h
  obtain ⟨⟨bs,ys,t⟩,he,hh⟩ := Option.bind_eq_some_iff.mp h
  cases bs with
  | nil => cases hh
  | cons b bs => cases hh; exact ⟨_,he⟩

theorem block (zs : List ℤ) (tail : Bits) :
    ∃ t, skip zs.length (zs.flatMap integer ++ tail) = some (tail,t) ∧
      2*t = 3*(zs.flatMap integer).length+2*zs.length := by
  induction zs with
  | nil => exact ⟨0,rfl,rfl⟩
  | cons a zs ih =>
    obtain ⟨t,ht,hb⟩ := ih
    obtain ⟨w,hw⟩ := field a (zs.flatMap integer ++ tail)
    refine ⟨3*a.natAbs.size+4+t,?_,?_⟩
    · rw [List.length_cons,List.flatMap_cons,List.append_assoc,skip,hw]
      simp only [Option.bind_eq_bind,Option.bind_some,ht,Option.pure_def]
    · rw [List.flatMap_cons,List.length_append,integer,List.length_cons,natural_length,List.length_cons]
      omega

theorem path (p : LiftPath.Path n k) (tail : Bits) :
    skip (PathSlice.count n k) (ResidualPath.encode p ++ tail) =
    some (tail,3*p.size+PathSlice.count n k) := by
  obtain ⟨t,ht,hb⟩ := block (QueuePathWriter.fields p) tail
  rw [QueuePathWriter.data,PathSlice.number] at ht hb
  rw [ResidualPath.length] at hb
  rw [ht,show t = 3*p.size+PathSlice.count n k by omega]

structure View where
  body : FieldSystem.Payload
  e : Option Bits
  raw : Bits

def view (r : Residual k) (tail : Bits) : View :=
  ⟨FieldSystem.payload r.s,r.ellipsoid,Retained.left r tail⟩

def read (k : ℕ) (xs : Bits) (h : MarkerPrefix.Starts k xs) : Option (View × Bits × ℕ) := do
  let (s,ys,t) := DirectHeader.result k xs h
  let (zs,u) ← skip (PathSlice.count s.width k) ys
  let (e,tail,v) ← DirectPath.frame zs
  return (⟨s,e,ys⟩,tail,t+u+v)

theorem exact (r : Residual k) (tail : Bits) (h : MarkerPrefix.Starts k (record r ++ tail)) :
    read k (record r ++ tail) h = some (view r tail,tail,PackedAccounting.cost r) := by
  simp only [record,List.append_assoc] at h ⊢
  rw [read,DirectHeader.result_spec r.s _ r.path.dimension h]
  have hw : (FieldSystem.payload r.s).width = r.s.n := rfl
  simp only [Option.bind_eq_bind,Option.bind_some,hw,path,DirectPath.frame_eq,
    ResidualFrame.exact,Option.pure_def,PackedAccounting.cost,view,Retained.left]

end FlatnessBits.PathCursor

namespace FlatnessBits.PathCursor
open LiftPath BranchTape ResidualStorage Retained
open PackedLeaf (Valid zero starts detects overhead charge)
variable {k : ℕ}

def point (k : ℕ) (v : View) (bs : Bits) (h : PathSlice.Valid v.body.width k v.raw bs) :=
  let a := PathSlice.replay v.body.width k v.raw bs h
  let b := RoutineRun.attach [false] a.1
  (b.1,a.2+b.2)

def fetch (k : ℕ) (xs : Bits) (h : Valid k xs) : Option (Option (View × Bits × Bool) × ℕ) :=
  match e : LiveGuard.probe xs with
  | (true,_,t) => some (none,t)
  | (false,ys,t) => do
    let (b,u) ← zero ys
    let (r,tail,v) ← PathCursor.read k ys (starts h e)
    return (some (r,tail,b),t+v+u)

theorem nil (h : Valid k []) : fetch k [] h = some (none,3) := rfl

theorem fetched (r : Residual k) (rs : Queue k) (h : Valid k (encode (r::rs))) :
    fetch k (encode (r::rs)) h =
      some (some (view r (encode rs),encode rs,decide (r.s.n = 0)),charge r) := by
  have hn : encode (r::rs) ≠ [] := nonempty r (encode rs)
  have e : LiveGuard.probe (encode (r::rs)) = (false,encode (r::rs),4) := by
    rw [LiveGuard.probe_eq,if_neg hn];simp [hn]
  have z : zero (encode (r::rs)) = some (decide (r.s.n = 0),overhead r.s) := by
    change zero (record r ++ encode rs) = _
    rw [record,List.append_assoc,List.append_assoc]
    exact detects _ _
  have a : ∀ hh : MarkerPrefix.Starts k (encode (r::rs)),
      PathCursor.read k _ hh = some (view r (encode rs),encode rs,PackedAccounting.cost r) :=
    fun hh ↦ PathCursor.exact r (encode rs) hh
  rw [fetch]
  split <;> rename_i he <;> rw [e] at he <;> cases he
  simp only [z,a,Option.bind_eq_bind,Option.bind_some,Option.pure_def,PackedLeaf.charge]


theorem parsed {xs tail : Bits} {v : View} {b : Bool} {u : ℕ} {h : Valid k xs}
    (e : fetch k xs h = some (some (v,tail,b),u)) :
    Valid k tail ∧ tail.length < xs.length ∧
      (b = true → PathSlice.Valid v.body.width k v.raw []) := by
  obtain ⟨rs,rfl⟩ := h
  cases rs with
  | nil => cases e
  | cons r rs =>
    rw [fetched] at e
    cases e
    refine ⟨⟨rs,rfl⟩,?_,?_⟩
    · have hp : 0 < (record r).length := List.length_pos_iff.mpr (by
        simpa using nonempty r [])
      change _ < (record r ++ encode rs).length
      rw [List.length_append];omega
    · intro hz
      exact ⟨r.path,ResidualFrame.pack r.ellipsoid ++ encode rs,0,rfl,
        PackedLeaf.empty_vector r (of_decide_eq_true hz)⟩

def scan (k : ℕ) (xs : Bits) (h : Valid k xs) : Option (Option Bits × ℕ) :=
  match e : fetch k xs h with
  | none => none
  | some (none,t) => some (none,t)
  | some (some (v,_,true),u) =>
    let w := point k v [] ((parsed e).2.2 rfl)
    some (some w.1,u+w.2)
  | some (some (_,tail,false),u) => do
    let (z,t) ← scan k tail (parsed e).1
    return (z,u+t)
termination_by xs.length
decreasing_by exact (parsed e).2.1

theorem scan_eq (k : ℕ) (xs : Bits) (h : Valid k xs) :
    scan k xs h = PackedLeaf.scan k xs h := by
  obtain ⟨rs,rfl⟩ := h
  induction rs with
  | nil =>
    change scan k [] _ = PackedLeaf.scan k [] _
    rw [PackedLeaf.end_scan,scan];rfl
  | cons r rs ih =>
    have g := fetched r rs ⟨_,rfl⟩
    by_cases hz : r.s.n = 0
    · rw [decide_eq_true hz] at g
      rw [PackedLeaf.stop r rs _ hz,scan]
      split <;> rename_i he <;> rw [g] at he <;> cases he
      rfl
    · rw [decide_eq_false hz] at g
      rw [PackedLeaf.skip r rs _ hz,scan]
      split <;> rename_i he <;> rw [g] at he <;> cases he
      rw [ih]
      cases PackedLeaf.scan k (encode rs) ⟨rs,rfl⟩ <;> rfl

end FlatnessBits.PathCursor

namespace FlatnessBits.PathCursor
open LiftPath BranchTape ResidualStorage Retained SystemReader
variable {k : ℕ}

/-- The retained parent path is consumed as a prefix of the tape.
Only the newly generated child is supplied in typed form. -/
def item (k : ℕ) (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs)
    (child : Residual s.n) :=
  let a := PathSlice.read s.n k xs h
  let path := WireWriter.join a (WireWriter.path child.path)
  WireWriter.join (WireWriter.join (WireWriter.systemWord child.s) path)
    (WireWriter.ellipsoid child.ellipsoid)

def emit (k : ℕ) (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :=
  WireWriter.collect (item k s xs h) rs

theorem valid (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :
    PackedLeaf.Valid k (emit k s xs h rs).1 := by
  obtain ⟨p,tail,hx⟩ := h
  let r : Residual k := ⟨s,none,p⟩
  let stack : Raw r := ⟨xs,tail,hx⟩
  obtain ⟨t,ht,_⟩ := PathCarry.written r stack rs
  exact ⟨_,congrArg Prod.fst ht⟩

def batch (k : ℕ) (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :=
  let a := emit k s xs h rs
  (scan k a.1 (valid s xs h rs)).map fun b ↦ (PackedLeaf.package a.1 b.1,a.2+b.2)

theorem batch_eq (r : Residual k) (tail : Bits) (rs : Queue r.s.n)
    (h : PathSlice.Starts r.s.n k (left r tail)) :
    batch k r.s (left r tail) h rs = PathCarry.batch r (saved r tail) rs := by
  simp only [batch,scan_eq]
  rfl

def direction (k : ℕ) (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw)
    (xs : Bits) : Option (Sum Bits Bits × ℕ) := do
  let (d,tail,u) ← ReadSystem.many CompactSigned.int s.n xs
  let v ← TagReader.finish tail
  let (rs,t) ← PathCarry.children s d
  let (a,w) ← batch k s raw h rs
  return (a,u+v+t+w)

theorem direction_eq (r : Residual k) (tail xs : Bits) (h : PathSlice.Starts r.s.n k (left r tail)) :
    direction k r.s (left r tail) h xs = BatchVisit.direction r (saved r tail) xs := by
  rw [direction,BatchVisit.direction,show batch k r.s (left r tail) h =
    PathCarry.batch r (saved r tail) from funext (fun rs ↦ batch_eq r tail rs h)]

def Active (k : ℕ) (v : View) := ∃ (r : Residual k) (tail : Bits),
  v = view r tail ∧ MarkerResidual.Active r

theorem body_ok {v : View} (h : Active k v) : FieldSystem.Valid v.body := by
  obtain ⟨r,tail,rfl,_⟩ := h
  exact FieldSystem.valid _

theorem prefix_ok {v : View} (h : Active k v) :
    PathSlice.Starts (FieldSystem.pack v.body (body_ok h)).n k v.raw := by
  obtain ⟨r,tail,rfl,_⟩ := h
  exact ⟨r.path,ResidualFrame.pack r.ellipsoid ++ tail,rfl⟩

def branch (k : ℕ) (v : View) (h : Active k v) (xs : Bits) :=
  direction k (FieldSystem.pack v.body (body_ok h)) v.raw (prefix_ok h) xs

theorem branch_eq (r : Residual k) (tail xs : Bits) (h : Active k (view r tail)) :
    branch k (view r tail) h xs = BatchVisit.direction r (saved r tail) xs := by
  have go : ∀ s : Input, s = r.s → ∀ hs : PathSlice.Starts s.n k (left r tail),
      direction k s (left r tail) hs xs = BatchVisit.direction r (saved r tail) xs := by
    intro s e;subst s;exact direction_eq r tail xs
  exact go _ (FieldSystem.packed r.s _) _

end FlatnessBits.PathCursor

namespace FlatnessBits.PathCursor
open LiftPath Retained
variable {k : ℕ}

theorem ellipsoid_ok {v : View} (h : Active k v) {xs : Bits} (e : v.e = some xs) :
    MarkerHeader.Encoded k (RoutineRun.attach [] xs).1 := by
  obtain ⟨r,tail,rfl,hr⟩ := h
  exact MarkerResidual.legal r hr e

def answer (k : ℕ) (v : View) (h : Active k v) : Option (Bits × ℕ) :=
  match e : v.e with
  | none => none
  | some xs => do
    let a := RoutineRun.attach [] xs
    let (zs,t) ← HaltEllipsoid.onTape k false a.1 (ellipsoid_ok h e)
    let (bs,w) := RoutineRun.attach [] zs
    return (bs,a.2+t+w)

theorem answer_eq (r : Residual k) (tail : Bits) (h : Active k (view r tail))
    (hr : MarkerResidual.Active r) :
    answer k (view r tail) h = HaltResidual.answer r hr := by
  rw [answer,HaltResidual.answer]
  simp only [view]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu; rfl

def Legal (k : ℕ) (v : View) (xs : Bits) :=
  ∀ bs t, TagReader.tag xs = some (false,bs,t) → PathSlice.Valid v.body.width k v.raw bs

theorem legal {v : View} (h : Active k v) {xs : Bits} {t : ℕ}
    (he : answer k v h = some (xs,t)) : Legal k v xs := by
  obtain ⟨r,tail,rfl,hr⟩ := h
  rw [answer_eq r tail _ hr] at he
  intro bs u hu
  exact PackedPoint.ready r (saved r tail) (BatchVisit.legal r hr he bs u hu)

def dispatch (k : ℕ) (v : View) (h : Active k v) (xs : Bits) (hl : Legal k v xs) :
    Option (Sum Bits Bits × ℕ) :=
  match e : TagReader.tag xs with
  | none => none
  | some (false,bs,t) =>
    let w := point k v bs (hl bs t e)
    some (.inl w.1,t+w.2)
  | some (true,bs,t) => (branch k v h bs).map fun y ↦ (y.1,t+y.2)

theorem dispatch_eq (r : Residual k) (tail xs : Bits) (h : Active k (view r tail))
    (hl : Legal k (view r tail) xs) (hr : BatchVisit.Legal r xs) :
    dispatch k (view r tail) h xs hl = BatchVisit.dispatch r (saved r tail) xs hr := by
  rw [dispatch,BatchVisit.dispatch]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  · rfl
  · rw [branch_eq]

def visit (k : ℕ) (v : View) (h : Active k v) : Option (Sum Bits Bits × ℕ) :=
  match e : answer k v h with
  | none => none
  | some (xs,t) => (dispatch k v h xs (legal h e)).map fun a ↦ (a.1,t+a.2)

theorem visit_eq (r : Residual k) (tail : Bits) (h : Active k (view r tail))
    (hr : MarkerResidual.Active r) :
    visit k (view r tail) h = BatchVisit.visit r (saved r tail) hr := by
  rw [visit,BatchVisit.visit]
  split <;> rename_i he <;> rw [answer_eq r tail _ hr] at he <;>
    split <;> rename_i hu <;> rw [he] at hu <;> cases hu
  all_goals rw [dispatch_eq r tail _ _ _ (BatchVisit.legal r hr he)]

end FlatnessBits.PathCursor

namespace FlatnessBits.PathCursor
open LiftPath BranchTape ResidualStorage
open MarkerQueue (Packet packet Live)
open BatchLoop (Action)
open LiveGuard (probe restored measure)
variable {k : ℕ}

theorem head {p : Packet k} {hn : p.val ≠ []} {v : View} {tail : Bits} {i : ℕ}
    (he : read k p.val (MarkerQueue.starts hn) = some (v,tail,i)) :
    ∃ r : Residual k, v = view r tail ∧ MarkerQueue.Head r tail := by
  obtain ⟨xs,rs,rfl,hl⟩ := p
  cases rs with
  | nil => exact (hn rfl).elim
  | cons r rs =>
    have e := (PathCursor.exact r (encode rs) (MarkerQueue.starts hn)).symm.trans he
    cases e
    exact ⟨r,rfl,rs,rfl,hl⟩

theorem active_head {p : Packet k} {hn : p.val ≠ []} {v : View} {tail : Bits} {i : ℕ}
    (he : read k p.val (MarkerQueue.starts hn) = some (v,tail,i)) : Active k v := by
  obtain ⟨r,rfl,hh⟩ := head (hn:=hn) he
  exact ⟨r,tail,rfl,MarkerQueue.active hh⟩

theorem next_live {p : Packet k} {hn : p.val ≠ []} {v : View} {tail ts : Bits} {i u : ℕ}
    (he : read k p.val (MarkerQueue.starts hn) = some (v,tail,i))
    (hv : visit k v (active_head (hn:=hn) he) = some (.inr ts,u)) :
    Live k (WireJoin.push ts tail).1 := by
  obtain ⟨r,rfl,hh⟩ := head (hn:=hn) he
  rw [visit_eq r tail _ (MarkerQueue.active hh)] at hv
  exact BatchLoop.next_live hh (Retained.saved r tail) hv

def step (p : Packet k) (hn : p.val ≠ []) : Option (Action k × ℕ) :=
  match hi : read k p.val (MarkerQueue.starts hn) with
  | none => none
  | some (v,tail,i) =>
    match hu : visit k v (active_head (hn:=hn) hi) with
    | none => none
    | some (.inl z,t) => some (.found z,i+t)
    | some (.inr ts,t) =>
      let w := WireJoin.push ts tail
      some (.next ⟨w.1,next_live (hn:=hn) hi hu⟩,i+t+w.2)

theorem step_eq (p : Packet k) (hn : p.val ≠ []) : step p hn = BatchLoop.step p hn := by
  obtain ⟨xs,rs,rfl,hl⟩ := p
  cases rs with
  | nil => exact (hn rfl).elim
  | cons r rs =>
    change (packet (r::rs) hl).val ≠ [] at hn
    change step (packet (r::rs) hl) hn = BatchLoop.step (packet (r::rs) hl) hn
    have e : read k (packet (r::rs) hl).val (MarkerQueue.starts hn) = _ :=
      PathCursor.exact r (encode rs) (MarkerQueue.starts hn)
    have g := Retained.head hl (PackedAccounting.charge r rs hl)
    rw [Retained.parse,dif_neg hn] at g
    rw [step]
    split <;> rename_i he <;> rw [e] at he <;> cases he
    symm
    rw [BatchLoop.step]
    split <;> rename_i hg <;> rw [g] at hg <;> cases hg
    dsimp only
    split <;> rename_i hv <;> split <;> rename_i hw <;>
      rw [visit_eq r (encode rs) _ (hl r List.mem_cons_self)] at hw <;>
      change BatchVisit.visit r (Retained.saved r (encode rs)) _ = _ at hv <;>
      rw [hv] at hw <;> cases hw <;> rfl

end FlatnessBits.PathCursor

namespace FlatnessBits.PathCursor
open LiftPath BranchTape ResidualStorage
open MarkerQueue (Packet packet Live)
open BatchLoop (Action)
open LiveGuard (probe restored measure)
variable {k : ℕ}

def perform (p : Packet k) (xs : Bits) (he : xs = p.val) (hn : p.val ≠ []) :
    Option (Action k × ℕ) :=
  step ⟨xs,by rw [he];exact p.property⟩ (by change xs ≠ [];rwa [he])

theorem perform_eq : @perform = @BatchLoop.perform := by
  funext k p xs he hn
  subst xs
  exact step_eq p hn

def tick (p : Packet k) : Option (Option (Action k) × ℕ) :=
  match h : probe p.val with
  | (true,_,t) => some (none,t)
  | (false,xs,t) =>
    let a := restored p h
    (perform p xs a.1 a.2).map fun y ↦ (some y.1,t+y.2)

theorem tick_eq (p : Packet k) : tick p = BatchLoop.tick p := by
  rw [tick,BatchLoop.tick,perform_eq]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu <;> rfl

theorem descends {p q : Packet k} {t : ℕ}
    (h : tick p = some (some (.next q),t)) : measure q < measure p :=
  BatchLoop.descends (by rwa [tick_eq] at h)

def loop (p : Packet k) : Option (Bits × ℕ) :=
  match _ht : tick p with
  | none => none
  | some (none,t) =>
    let v := RoutineRun.attach [true] []
    some (v.1,t+v.2)
  | some (some (.found z),t) => some (z,t)
  | some (some (.next q),t) => do
    let (a,u) ← loop q
    return (a,t+u)
termination_by measure p
decreasing_by exact descends _ht

theorem loop_eq (p : Packet k) : loop p = BatchLoop.loop p := by
  rw [loop,BatchLoop.loop]
  split <;> rename_i he <;> split <;> rename_i hu <;>
    rw [tick_eq] at he <;> rw [he] at hu <;> cases hu
  all_goals first | rfl | rw [loop_eq]
termination_by measure p
decreasing_by solve_by_elim [descends]

end FlatnessBits.PathCursor

namespace FlatnessBits.PathCursor
open LiftPath BranchTape SystemReader Polynomial
open WireStart (Good)
variable {k : ℕ}

def seed (rs : Queue k) : Option (Sum Bits Bits × ℕ) :=
  let a := WireWriter.collect WireWriter.item rs
  (scan k a.1 (by
    obtain ⟨t,ht,_⟩ := QueueOutput.certified rs
    refine ⟨rs,?_⟩
    unfold QueueOutput.emit at ht
    simp only [a,WireWriter.collect_eq,WireWriter.item_eq,ht])).map
    fun b ↦ (PackedLeaf.package a.1 b.1,a.2+b.2)

theorem seed_eq (rs : Queue k) : seed rs = PackedLeaf.batch rs := by
  simp only [seed,PackedLeaf.batch,scan_eq]

def next (k : ℕ) (t : ℕ) (y : Sum Bits Bits) (h : Good k y) : Option (Bits × ℕ) :=
  match y with
  | .inl bs => some (bs,t)
  | .inr bs => (loop ⟨bs,h⟩).map fun a ↦ (a.1,t+a.2)

theorem next_eq : @next = @WireStart.next := by
  funext k t y h
  cases y <;> simp only [next,WireStart.next,loop_eq]

def resume (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a) : Option (Bits × ℕ) :=
  match he : seed a.toList with
  | none => none
  | some (y,t) => next s.n t y (WireStart.valid s a ha (by rwa [seed_eq] at he))

theorem resume_eq : @resume = @WireStart.resume := by
  funext s a ha
  rw [resume,WireStart.resume,next_eq]
  split <;> rename_i he <;> rw [seed_eq] at he <;> split <;> rename_i hu <;>
    rw [he] at hu <;> cases hu; rfl

def start (s : Input) (xs : Bits) (h : xs = s.encode) : Option (Bits × ℕ) :=
  match he : DirectInitial.initial s.A s.b xs h with
  | none => none
  | some (a,t) => (resume s a (WireStart.legal s xs h he)).map fun v ↦ (v.1,t+v.2)

theorem start_eq : @start = @WireStart.start := by
  funext s xs h
  rw [start,WireStart.start,resume_eq]
  split <;> rename_i he <;> split <;> rename_i hu <;> rw [he] at hu <;> cases hu; rfl

def run (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) :=
  let z := DirectHeader.systemInput k xs h
  (start z.1 xs (by
    obtain ⟨s,rfl,hs⟩ := h
    simp only [z,DirectHeader.decoded s k hs])).map (fun a ↦ (a.1,z.2+a.2))

theorem run_eq : @run = @WireStart.run := by
  funext k xs h
  simp only [run,WireStart.run,start_eq]

theorem certified (k : ℕ) :
    ∃ f : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ a t, run k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode a,t) ∧
      TapeEnd.valid A b a ∧ (TapeReplay.encode a).length < t ∧
      t + (TapeReplay.encode a).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  rw [run_eq]
  exact WireStart.certified k

open FrontierWeight QueueTraffic
theorem input_to_output (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z a t u ls,
    DirectInitial.initial A b (system A b) rfl = some (a,t) ∧
    Issued a.toList (TapeReplay.encode z) u ls ∧
    run k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ =
      some (TapeReplay.encode z,MarkerHeader.cost ⟨m,k,A,b⟩+(t+u)) ∧
    TapeEnd.valid A b z ∧ ls.length ≤ weight k + 2 ∧
    (system A b).length + ls.sum + ls.length < MarkerHeader.cost ⟨m,k,A,b⟩+(t+u) ∧
    MarkerHeader.cost ⟨m,k,A,b⟩+(t+u) ≤ f.eval (rational_linear_system_encoding_size A b) := by
  rw [run_eq]
  exact QueueTraffic.input_to_output k

end FlatnessBits.PathCursor
