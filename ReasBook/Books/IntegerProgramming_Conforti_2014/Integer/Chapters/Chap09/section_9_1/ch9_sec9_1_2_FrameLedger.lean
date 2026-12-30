/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameCursor

namespace FlatnessBits.FrameCursor
open LiftPath BranchTape ResidualStorage
variable {k n : ℕ}

theorem consumed (p : LiftPath.Path k n) (e : Option Bits) :
    debit p e = (ResidualPath.encode p ++ ResidualFrame.pack e).length +
      e.elim 0 List.length + 2 := by
  rw [debit,List.length_append,ResidualPath.length,ResidualFrame.length]
  omega

theorem record_paid (r : Residual k) : (record r).length < cost r := by
  have h := PackedLeaf.system_paid r.s
  rw [record,List.length_append,List.length_append,cost,consumed,List.length_append]
  omega

theorem count_le (p : LiftPath.Path k n) : PathSlice.count k n ≤ p.size := by
  have hl (xs : List ℤ) : 2*xs.length ≤ (xs.flatMap integer).length := by
    induction xs with
    | nil => exact le_rfl
    | cons a xs ih =>
      rw [List.length_cons,List.flatMap_cons,List.length_append,integer,List.length_cons,
        natural_length]
      omega
  have h := hl (QueuePathWriter.fields p)
  rw [PathSlice.number,QueuePathWriter.data,ResidualPath.length] at h
  omega

theorem balanced (r : Residual k) : saving r ≤ cost r := by
  have h := count_le r.path
  unfold saving cost debit
  omega

theorem scan_paid (rs : Queue k) {a : Option Bits} {t : ℕ}
    (h : scan k (encode rs) ⟨rs,rfl⟩ = some (a,t)) :
    a.elim (encode rs).length List.length < t ∧ discount rs ≤ t := by
  induction rs generalizing t with
  | nil =>
    change scan k [] ⟨[],rfl⟩ = some (a,t) at h
    rw [end_scan] at h
    cases h
    exact ⟨by change 0 < 3;decide,Nat.zero_le _⟩
  | cons r rs ih =>
    have hr := record_paid r
    have hs := balanced r
    rw [discount]
    by_cases hz : r.s.n = 0
    · obtain ⟨u,hu,hl,_⟩ := recovered r rs ⟨_,rfl⟩ hz
      rw [hu] at h
      cases h
      rw [if_pos hz]
      simp only [Option.elim,charge]
      omega
    · rw [skip r rs _ hz] at h
      obtain ⟨⟨b,u⟩,hu,he⟩ := Option.map_eq_some_iff.mp h
      cases he
      obtain ⟨h1,h2⟩ := ih hu
      rw [if_neg hz]
      have l : (encode (r::rs)).length = (record r).length + (encode rs).length :=
        List.length_append
      cases b <;> simp only [Option.elim,charge,l] at * <;> omega

end FlatnessBits.FrameCursor

namespace FlatnessBits.FrameCursor
open SystemReader BranchTape
open PackedLeaf (volume package)
open PathCursor (View Active Legal)
variable {k : ℕ}

/-- For any legal, concretely written batch, the scanner pays for the emitted
answer or for the entire surviving queue, including the case of an empty queue. -/
theorem scan_output (xs : Bits) (h : PackedLeaf.Valid k xs) {a : Option Bits} {t : ℕ}
    (he : scan k xs h = some (a,t)) : volume (package xs a) < t := by
  obtain ⟨rs,rfl⟩ := h
  have le := (scan_paid rs he).1
  cases a <;> exact le

theorem packed (xs : Bits) (v : ℕ) (h : PackedLeaf.Valid k xs) {y : Sum Bits Bits} {t : ℕ}
    (he : ((scan k xs h).map fun b ↦ (package xs b.1,v+b.2)) = some (y,t)) :
    v + volume y < t := by
  obtain ⟨⟨a,u⟩,hu,he'⟩ := Option.map_eq_some_iff.mp he
  cases he'
  exact Nat.add_lt_add_left (scan_output _ h hu) _

theorem seed_paid (rs : Queue k) {y : Sum Bits Bits} {t : ℕ} (he : seed rs = some (y,t)) :
    (WireWriter.collect WireWriter.item rs).2 + volume y < t := by
  unfold seed at he
  exact packed _ _ _ he

theorem batch_paid (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs)
    (rs : Queue s.n) {y : Sum Bits Bits} {t : ℕ} (he : batch k s xs h rs = some (y,t)) :
    (PathCursor.emit k s xs h rs).2 + volume y < t := by
  unfold batch at he
  exact packed _ _ _ he

theorem direction_paid (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs)
    (ds : Bits) {y : Sum Bits Bits} {t : ℕ} (he : direction k s xs h ds = some (y,t)) :
    volume y < t := by
  rw [direction] at he
  obtain ⟨⟨d,tail,u⟩,_,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨v,_,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨rs,w⟩,_,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨a,l⟩,he,hl⟩ := Option.bind_eq_some_iff.mp he
  cases hl
  obtain ⟨⟨b,j⟩,hb,eq⟩ := Option.map_eq_some_iff.mp he
  cases eq
  have := batch_paid s xs h rs hb
  dsimp only
  omega

theorem dispatch_paid (v : View) (h : Active k v) (xs : Bits) (hl : Legal k v xs)
    {y : Sum Bits Bits} {t : ℕ} (he : dispatch k v h xs hl = some (y,t)) :
    volume y < t := by
  rw [dispatch] at he
  split at he
  · contradiction
  · rename_i bs u e
    cases he
    simp only [PathCursor.point,RoutineRun.attached,volume,Sum.elim_inl,
      List.length_append,List.length_cons,List.length_nil]
    omega
  · obtain ⟨⟨a,j⟩,ha,eq⟩ := Option.map_eq_some_iff.mp he
    cases eq
    unfold branch at ha
    exact (direction_paid _ _ _ _ ha).trans_le (Nat.le_add_left _ _)

theorem answer_paid (v : View) (h : Active k v) {xs : Bits} {t : ℕ}
    (he : PathCursor.answer k v h = some (xs,t)) :
    2*(v.e.getD []).length + 2*xs.length + 4 ≤ t := by
  rw [PathCursor.answer] at he
  split at he
  · contradiction
  · rename_i raw e
    obtain ⟨⟨out,u⟩,_,eq⟩ := Option.bind_eq_some_iff.mp he
    simp only [RoutineRun.attached,List.nil_append,List.length_nil,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rw [e]
    simp only [Option.getD_some]
    omega

theorem visit_paid (v : View) (h : Active k v) {y : Sum Bits Bits} {t : ℕ}
    (he : visit k v h = some (y,t)) :
    ∃ xs u, PathCursor.answer k v h = some (xs,u) ∧
      2*(v.e.getD []).length + 2*xs.length + 4 + volume y < t := by
  rw [visit] at he
  split at he
  · contradiction
  · rename_i xs u hu
    obtain ⟨⟨a,j⟩,ha,eq⟩ := Option.map_eq_some_iff.mp he
    cases eq
    exact ⟨xs,u,hu,Nat.add_lt_add_of_le_of_lt (answer_paid _ _ hu) (dispatch_paid _ _ _ _ ha)⟩

end FlatnessBits.FrameCursor

namespace FlatnessBits.FrameLedger
open LiftPath BranchTape ResidualStorage FrameCursor
open MarkerQueue (Packet)
open BatchLoop (Action)
open PathCursor (View Active)
variable {k : ℕ}

/-- The last record need not exhaust the queue.  Unread siblings are charged
only when they are copied into a new queue. -/
structure Event where
  consumed : ℕ
  ellipse : Bits
  certificate : Bits
  children : Bits
  written : Bits

def Event.weight (x : Event) :=
  x.consumed + 2*x.ellipse.length + 2*x.certificate.length +
    x.children.length + x.written.length

def output : Action k → Bits
  | .found bs => bs
  | .next q => q.val

def event (p : Packet k) (v : View) (tail ans : Bits) (y : Sum Bits Bits) : Event :=
  match y with
  | .inl bs => ⟨p.val.length-tail.length,v.e.getD [],ans,[],bs⟩
  | .inr ts => ⟨p.val.length,v.e.getD [],ans,ts,(WireJoin.push ts tail).1⟩

/-- An event is tied to the guarded step, the actual head reader, the
ellipsoid solver, the dispatch and the final write. -/
def Observed (p : Packet k) (a : Action k) (t : ℕ) (x : Event) :=
  tick p = some (some a,t) ∧ x.written = output a ∧
    ∃ (hn : p.val ≠ []) (v : View) (tail ans : Bits) (i u j : ℕ) (hv : Active k v)
      (y : Sum Bits Bits),
      read k p.val (present hn) = (v,tail,i) ∧ PathCursor.answer k v hv = some (ans,u) ∧
      visit k v hv = some (y,j) ∧ x = event p v tail ans y ∧
      t = 4+(i+j+y.elim (fun _ ↦ 0) (fun ts ↦ (WireJoin.push ts tail).2))

theorem prefix_cost {p : Packet k} {hn : p.val ≠ []} {v : View} {tail : Bits} {i : ℕ}
    (he : read k p.val (present hn) = (v,tail,i)) : tail.length ≤ p.val.length ∧ p.val.length < i + tail.length := by
  obtain ⟨r,ys,e⟩ := present hn
  have g : ∀ (bs : Bits) (h : Prefix k bs), bs = record r ++ ys →
      (read k bs h).2.1.length ≤ bs.length ∧ bs.length < (read k bs h).2.2 + (read k bs h).2.1.length := by
    intro bs h hb
    subst bs
    rw [FrameCursor.exact,List.length_append]
    exact ⟨Nat.le_add_left _ _,Nat.add_lt_add_right (record_paid r) _⟩
  simpa only [he] using g _ (present hn) e

theorem nonempty (p : Packet k) (hn : p.val ≠ []) :
    tick p = (step p hn).map fun z ↦ (some z.1,4+z.2) := by
  have e : LiveGuard.probe p.val = (false,p.val,4) := by
    rw [LiveGuard.probe_eq,if_neg hn]
    simp [hn]
  rw [tick]
  split <;> rename_i he <;> rw [e] at he <;> cases he
  rfl

theorem empty (p : Packet k) (hn : p.val = []) : tick p = some (none,3) := by
  have e : LiveGuard.probe p.val = (true,[],3) := by rw [hn];rfl
  rw [tick]
  split <;> rename_i he <;> rw [e] at he <;> cases he
  rfl

theorem observed (p : Packet k) {a : Action k} {t : ℕ}
    (ht : tick p = some (some a,t)) : ∃ x, Observed p a t x := by
  by_cases hn : p.val = []
  · rw [empty p hn] at ht;cases ht
  have hm := ht
  rw [nonempty p hn] at hm
  obtain ⟨⟨b,w⟩,hb,hw⟩ := Option.map_eq_some_iff.mp hm
  cases hw
  let z := read k p.val (present hn)
  have h := head p hn
  change Good k z.1 z.2.1 at h
  change move k z.1 z.2.1 z.2.2 h = some (b,w) at hb
  rw [move] at hb
  split at hb
  · contradiction
  · rename_i bs j he
    obtain ⟨ans,u,hu,_⟩ := visit_paid _ _ he
    cases hb
    exact ⟨_,ht,rfl,hn,z.1,z.2.1,ans,z.2.2,u,j,active h,.inl bs,rfl,hu,he,rfl,rfl⟩
  · rename_i ts j he
    obtain ⟨ans,u,hu,_⟩ := visit_paid _ _ he
    cases hb
    exact ⟨_,ht,rfl,hn,z.1,z.2.1,ans,z.2.2,u,j,active h,.inr ts,rfl,hu,he,rfl,rfl⟩

theorem charged {p : Packet k} {a : Action k} {t : ℕ} {x : Event} (h : Observed p a t x) :
    x.weight + 10 ≤ t := by
  obtain ⟨_,_,hn,v,tail,ans,i,u,j,hv,y,hr,ha,hy,rfl,rfl⟩ := h
  have b := prefix_cost (hn:=hn) hr
  obtain ⟨bs,w,hw,hc⟩ := visit_paid _ _ hy
  rw [ha] at hw
  cases hw
  cases y with
  | inl z =>
    change _ + z.length < j at hc
    simp only [event,Event.weight,List.length_nil,Sum.elim_inl]
    omega
  | inr ts =>
    change _ + ts.length < j at hc
    simp only [event,Event.weight,Sum.elim_inr,WireJoin.push_eq,QueueOutput.pushed,List.length_append]
    omega

end FlatnessBits.FrameLedger

namespace FlatnessBits.FrameLedger
open FrameCursor
open MarkerQueue (Packet)
open LiveGuard (measure)
variable {k : ℕ}

def reject : Event := ⟨0,[],[],[],[true]⟩

inductive History : Packet k → Bits → ℕ → List Event → Prop
  | empty (p : Packet k) (h : p.val = []) : History p [true] 6 [reject]
  | found (p : Packet k) (bs : Bits) (t : ℕ) (x : Event)
      (he : Observed p (.found bs) t x) : History p bs t [x]
  | next (p q : Packet k) (bs : Bits) (u t : ℕ) (x : Event) (xs : List Event)
      (he : Observed p (.next q) u x) (later : History q bs t xs) :
      History p bs (u+t) (x::xs)

def work (xs : List Event) := (xs.map Event.weight).sum

theorem history_cost {p : Packet k} {bs : Bits} {t : ℕ} {xs : List Event}
    (h : History p bs t xs) :
    work xs + 5*xs.length ≤ t ∧ xs.length ≤ measure p + 1 ∧
    ∃ ys x, xs = ys ++ [x] ∧ x.written = bs := by
  induction h with
  | empty => exact ⟨by decide,by simp,[],reject,rfl,rfl⟩
  | found p bs t x he =>
    have hc := charged he
    exact ⟨by simp [work];omega,by simp,[],x,rfl,he.2.1⟩
  | next p q bs u t x xs he _ ih =>
    obtain ⟨h1,h2,ys,y,hy,ey⟩ := ih
    have hc := charged he
    have hd := descends he.1
    rw [show work (x::xs) = x.weight + work xs by simp [work],List.length_cons]
    exact ⟨by omega,by omega,x::ys,y,by rw [hy,List.cons_append],ey⟩

theorem trace (p : Packet k) {bs : Bits} {t : ℕ} (h : loop p = some (bs,t)) :
    ∃ xs, History p bs t xs := by
  rw [loop] at h
  split at h
  · contradiction
  · rename_i i hi
    by_cases e : p.val = []
    · rw [empty p e] at hi
      cases hi
      rw [RoutineRun.attached] at h
      cases h
      exact ⟨_,.empty _ e⟩
    rw [nonempty p e] at hi
    obtain ⟨⟨_,_⟩,_,g⟩ := Option.map_eq_some_iff.mp hi
    cases g
  · rename_i z v hv
    cases h
    obtain ⟨x,hx⟩ := observed p hv
    exact ⟨_,.found _ _ _ _ hx⟩
  · rename_i q i hi
    obtain ⟨⟨a,j⟩,ha,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    obtain ⟨xs,hxs⟩ := trace q ha
    obtain ⟨x,hx⟩ := observed p hi
    exact ⟨_,.next _ _ _ _ _ _ _ hx hxs⟩
termination_by measure p
decreasing_by solve_by_elim [descends]

theorem replay {p : Packet k} {bs : Bits} {t : ℕ} {xs : List Event}
    (h : History p bs t xs) : loop p = some (bs,t) := by
  induction h with
  | empty p hp =>
    rw [loop]
    split <;> rename_i he <;> rw [empty _ hp] at he <;> cases he
    rw [RoutineRun.attached]; rfl
  | found p bs t x he =>
    rw [loop]
    split <;> rename_i h <;> rw [he.1] at h <;> cases h
    rfl
  | next p q bs u t x xs he _ ih =>
    rw [loop]
    split <;> rename_i h <;> rw [he.1] at h <;> cases h
    rw [ih];rfl

end FlatnessBits.FrameLedger

namespace FlatnessBits.FrameLedger
open FrameCursor LiftPath BranchTape FrontierWeight SystemReader ResidualStorage
open MarkerQueue (packet)
variable {k : ℕ}

theorem initial_write (rs : Queue k) :
    2*(encode rs).length+2 ≤ (WireWriter.collect WireWriter.item rs).2 := by
  obtain ⟨v,hv,_⟩ := QueueOutput.certified rs
  have he : WireWriter.collect WireWriter.item rs = (encode rs,v) := by
    rw [WireWriter.collect_eq,WireWriter.item_eq]
    exact hv
  have h (ts : Queue k) :
      2*(WireWriter.collect WireWriter.item ts).1.length+2 ≤
        (WireWriter.collect WireWriter.item ts).2 := by
    cases ts with
    | nil => rw [WireWriter.collect,RoutineRun.attached];exact le_rfl
    | cons r rest =>
      rw [WireWriter.collect,WireWriter.join,WireJoin.result]
      simp only [List.reverse_nil,List.nil_append,List.length_append]
      omega
  simpa only [he] using h rs

inductive Issued (rs : Queue k) : Bits → ℕ → List Event → Prop
  | found (bs : Bits) (t : ℕ) (he : seed rs = some (.inl bs,t)) :
      Issued rs bs t [⟨0,[],[],[],bs⟩]
  | queued (bs : Bits) (t u : ℕ) (xs : List Event) (hl : live rs)
      (he : seed rs = some (.inr (encode rs),t))
      (hh : History (packet rs hl) bs u xs) :
      Issued rs bs (t+u) (⟨0,[],[],[],encode rs⟩ :: xs)

theorem issued (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a)
    {bs : Bits} {t : ℕ} (h : resume s a ha = some (bs,t)) :
    ∃ xs, Issued a.toList bs t xs := by
  rw [resume] at h
  split at h
  · contradiction
  · rename_i y i he
    cases y with
    | inl zs =>
      cases h
      exact ⟨_,.found _ _ he⟩
    | inr zs =>
      have e : zs = encode a.toList := by
        obtain ⟨v,hv,_⟩ := paid (seed_cost _) he
        rw [PathCursor.seed_eq] at hv
        obtain ⟨z,_,_,_,hg,_⟩ := PackedLeaf.certified a.toList
        rw [hg] at hv
        cases z <;> cases hv
        rfl
      subst zs
      have hl : live a.toList := by
        obtain ⟨ts,eq,ht⟩ := show MarkerQueue.Live s.n (encode a.toList) from seed_good s a ha he
        rwa [ResidualStorage.injective s.n eq]
      change ((loop (packet a.toList hl)).map fun b ↦ (b.1,i+b.2)) = _ at h
      obtain ⟨⟨b,v⟩,hb,hv⟩ := Option.map_eq_some_iff.mp h
      cases hv
      obtain ⟨xs,hxs⟩ := trace _ hb
      exact ⟨_,.queued _ _ _ xs hl he hxs⟩

theorem ledger {rs : Queue k} {bs : Bits} {u : ℕ} {xs : List Event} (h : Issued rs bs u xs) :
    xs.length ≤ total rs+2 ∧ 2*(encode rs).length + work xs + 3*xs.length ≤ u ∧
    ∃ ys x, xs = ys ++ [x] ∧ x.written = bs := by
  have hi := initial_write rs
  cases h with
  | found t he =>
    have ht := seed_paid _ he
    change _ + bs.length < u at ht
    refine ⟨by simp,?_,[],_,rfl,rfl⟩
    simp only [work,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Event.weight,List.length_cons,List.length_nil]
    omega
  | queued t v xs hl he hh =>
    have ht := seed_paid _ he
    change _ + (encode rs).length < t at ht
    obtain ⟨hv,hc,ys,y,hy,heq⟩ := history_cost hh
    rw [LiveGuard.measured] at hc
    simp only [List.length_cons]
    refine ⟨by omega,?_,⟨0,[],[],[],encode rs⟩::ys,y,?_,heq⟩
    · unfold work at *
      simp only [List.map_cons,List.sum_cons,Event.weight,List.length_nil]
      omega
    · rw [hy,List.cons_append]

theorem input_to_output (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z a t u xs,
    DirectInitial.initial A b (system A b) rfl = some (a,t) ∧
    Issued a.toList (TapeReplay.encode z) u xs ∧
    solve k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ =
      some (TapeReplay.encode z,MarkerHeader.cost ⟨m,k,A,b⟩+(t+u)) ∧
    TapeEnd.valid A b z ∧ xs.length ≤ weight k + 2 ∧
    (system A b).length + t + 2*(encode a.toList).length + work xs + 3*xs.length <
      MarkerHeader.cost ⟨m,k,A,b⟩+(t+u) ∧
    MarkerHeader.cost ⟨m,k,A,b⟩+(t+u) + (TapeReplay.encode z).length ≤
      f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨f,hf⟩ := FrameCursor.certified k
  refine ⟨f,?_⟩
  intro m A b
  let s : Input := ⟨m,k,A,b⟩
  obtain ⟨z,w,hw,hz,hb⟩ := hf A b
  have orig := hw
  change solve k s.encode ⟨s,rfl,le_rfl⟩ = some (TapeReplay.encode z,w) at hw
  simp only [solve,DirectHeader.decoded s k le_rfl] at hw
  obtain ⟨⟨out,v⟩,hv,ev⟩ := Option.map_eq_some_iff.mp hw
  cases ev
  rw [start] at hv
  split at hv
  · contradiction
  · rename_i a t ht
    obtain ⟨⟨ys,u⟩,hu,eu⟩ := Option.map_eq_some_iff.mp hv
    cases eu
    have ha := WireStart.legal s _ rfl ht
    obtain ⟨xs,hxs⟩ := issued s a ha hu
    obtain ⟨hl,hg,_⟩ := ledger hxs
    have hi := (WireStart.covers A b a ha).2.2
    have hc := PackedLeaf.system_paid s
    refine ⟨z,a,t,u,xs,ht,hxs,orig,hz,?_,?_,hb⟩
    · exact hl.trans (Nat.add_le_add_right hi _)
    · change (system A b).length < MarkerHeader.cost s at hc
      change _ < MarkerHeader.cost s + (t+u)
      omega

end FlatnessBits.FrameLedger
