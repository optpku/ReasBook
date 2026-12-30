/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackExit

/-! A queue continuation is one stack. A zero tag precedes a completed answer.
A one tag precedes the pending queue. The gate returns the completed answer
or leaves a nonempty queue in place, restoring even the first input bit. -/
namespace FlatnessBits.FrameGate
open StackExit
open MarkerQueue (Packet Live)
open BatchLoop (Action)
variable {k : ℕ}

def markCode : Program := [.push false false 2,.push false true 2,.halt]

def mark (b : Bool) (xs : Bits) : Bits × ℕ :=
  let r := (ReadDigits.trace markCode 2 ⟨if b then 1 else 0,xs,[],[]⟩).get
    (by cases b <;> rfl)
  r.2

theorem marked (b : Bool) (xs : Bits) : mark b xs = (b::xs,2) := by cases b <;> rfl

/-- Exit 8 carries the final answer on the output, exit 9 carries a nonempty
queue on the left stack. Exit 10 rejects a missing tag. -/
def code : Program :=
  [.pop false 10 1 4,.pop false 8 2 3,.emit false 1,.emit true 1,
   .pop false 5 6 7,.emit true 8,.push false false 9,.push false true 9,
   .halt,.halt,.halt]

def bump (r : Option (Config × ℕ)) := do
  let (s,t) ← r
  return (s,t+1)

theorem copy (xs acc : Bits) : trace code (2*xs.length+2) ⟨1,xs,[],acc⟩ =
    some (⟨8,[],[],xs.reverse++acc⟩,2*xs.length+2) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih =>
    have step : trace code (2*xs.length+2+2) ⟨1,b::xs,[],acc⟩ =
        bump (bump (trace code (2*xs.length+2) ⟨1,xs,[],b::acc⟩)) := by
      cases b <;> rfl
    rw [List.length_cons,Nat.mul_succ,step,ih,List.reverse_cons,List.append_assoc]
    rfl

theorem terminal (xs : Bits) :
    trace code (2*xs.length+3) ⟨0,false::xs,[],[]⟩ =
      some (⟨8,[],[],xs.reverse⟩,2*xs.length+3) := by
  have step : trace code (2*xs.length+3) ⟨0,false::xs,[],[]⟩ =
      bump (trace code (2*xs.length+2) ⟨1,xs,[],[]⟩) := rfl
  rw [step,copy,List.append_nil];rfl

theorem empty_queue : trace code 4 ⟨0,[true],[],[]⟩ = some (⟨8,[],[],[true]⟩,4) := rfl

theorem restore (b : Bool) (bs : Bits) :
    trace code 4 ⟨0,true::b::bs,[],[]⟩ = some (⟨9,b::bs,[],[]⟩,4) := by
  cases b <;> rfl

theorem missing : trace code 2 ⟨0,[],[],[]⟩ = some (⟨10,[],[],[]⟩,2) := rfl

theorem terminal_run (xs : Bits) : FlatnessBits.run code (false::xs) (2*xs.length+3) =
    some (xs,2*xs.length+3) := by
  simpa only [FlatnessBits.run,List.reverse_reverse] using projects (terminal xs)

theorem empty_run : FlatnessBits.run code [true] 4 = some ([true],4) := rfl

theorem terminates (xs : Bits) : TotalRun.Terminates code ⟨0,xs,[],[]⟩ := by
  match xs with
  | [] => exact ⟨2,rfl⟩
  | false::bs => exact ⟨_,by rw [projects (terminal bs)];rfl⟩
  | [true] => exact ⟨4,rfl⟩
  | true::b::bs => exact ⟨4,by cases b <;> rfl⟩

def route (xs : Bits) : Option (Sum Bits Bits × ℕ) :=
  let (s,t) := follow code ⟨0,xs,[],[]⟩ (terminates xs) 0
  match s.pc with
  | 8 => some (.inl s.written.reverse,t)
  | 9 => some (.inr s.left,t)
  | _ => none

theorem invalid : route [] = none := by
  rw [route,agrees _ missing]

theorem done (xs : Bits) : route (false::xs) = some (.inl xs,2*xs.length+3) := by
  simp only [route,agrees _ (terminal xs),Nat.zero_add,List.reverse_reverse]

theorem exhausted : route [true] = some (.inl [true],4) := by
  rw [route,agrees _ empty_queue];rfl

theorem busy {xs : Bits} (h : xs ≠ []) : route (true::xs) = some (.inr xs,4) := by
  obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_ne_nil h
  rw [route,agrees _ (restore b bs)];rfl

end FlatnessBits.FrameGate

namespace FlatnessBits.FrameGate
open MarkerQueue (Packet Live)
open LiveGuard (measure)
open BatchLoop (Action)
variable {k : ℕ}

def Valid (k : ℕ) (xs : Bits) := ∀ ys, xs = true::ys → Live k ys

theorem terminal_ok (k : ℕ) (xs : Bits) : Valid k (false::xs) := by
  intro ys e; cases e

theorem queue_ok (p : Packet k) : Valid k (true::p.val) := by
  intro ys e; cases e;exact p.property

theorem restore_queue {xs ys : Bits} {u : ℕ} (h : Valid k xs)
    (e : route xs = some (.inr ys,u)) : Live k ys ∧ ys ≠ [] ∧ xs = true::ys ∧ u = 4 := by
  match xs with
  | [] => rw [invalid] at e;cases e
  | false::bs => rw [done] at e;cases e
  | [true] => rw [exhausted] at e;cases e
  | true::b::bs =>
    have hn : b::bs ≠ [] := List.cons_ne_nil _ _
    rw [busy hn] at e
    cases e
    exact ⟨h _ rfl,hn,rfl,rfl⟩

def pack : Action k → Bits × ℕ
  | .found bs => mark false bs
  | .next q => mark true q.val

theorem packed (a : Action k) : Valid k (pack a).1 := by
  cases a with
  | found bs => rw [pack,marked];exact terminal_ok k bs
  | next q => rw [pack,marked];exact queue_ok q

noncomputable def rank (xs : Bits) (h : Valid k xs) : ℕ :=
  match xs with
  | true::bs => measure (k:=k) ⟨bs,h bs rfl⟩ + 1
  | _ => 0

theorem advance {xs ys : Bits} {u t : ℕ} {a : Action k} (h : Valid k xs)
    (e : route xs = some (.inr ys,u))
    (he : FrameCursor.step (k:=k) ⟨ys,(restore_queue h e).1⟩ (restore_queue h e).2.1 = some (a,t)) :
    rank (pack a).1 (packed a) < rank xs h := by
  have hl := (restore_queue h e).1
  have hn := (restore_queue h e).2.1
  have eq := (restore_queue h e).2.2.1
  subst xs
  let p : Packet k := ⟨ys,hl⟩
  change rank (pack a).1 (packed a) < measure p + 1
  cases a with
  | found bs => exact Nat.zero_lt_succ _
  | next q =>
    have hq : FrameCursor.tick p = some (some (.next q),4+t) := by
      rw [FrameLedger.nonempty p hn]
      change FrameCursor.step p hn = _ at he
      rw [he];rfl
    have hd := FrameCursor.descends hq
    exact Nat.succ_lt_succ hd

/-- Execution receives a tagged stack. The termination measure is erased. -/
def loop (k : ℕ) (xs : Bits) (h : Valid k xs) : Option (Bits × ℕ) :=
  match e : route xs with
  | none => none
  | some (.inl bs,t) => some (bs,t)
  | some (.inr ys,u) =>
    let a := restore_queue h e
    match _he : FrameCursor.step (k:=k) ⟨ys,a.1⟩ a.2.1 with
    | none => none
    | some (v,t) => do
      let w := pack v
      let (bs,j) ← loop k w.1 (packed v)
      return (bs,u+t+w.2+j)
termination_by rank xs h
decreasing_by exact advance h e _he

theorem halt (bs : Bits) (h : Valid k (false::bs)) :
    loop k (false::bs) h = some (bs,2*bs.length+3) := by
  rw [loop]
  split <;> rename_i e <;> rw [done] at e <;> cases e
  rfl

theorem reject (h : Valid k [true]) : loop k [true] h = some ([true],4) := by
  rw [loop]
  split <;> rename_i e <;> rw [exhausted] at e <;> cases e
  rfl

theorem update (p : Packet k) (hn : p.val ≠ []) {a : Action k} {t : ℕ}
    (he : FrameCursor.step p hn = some (a,t)) :
    loop k (true::p.val) (queue_ok p) =
      (loop k (pack a).1 (packed a)).map (fun r ↦ (r.1,4+t+(pack a).2+r.2)) := by
  rw [loop]
  split <;> rename_i e <;> rw [busy hn] at e <;> cases e
  dsimp only
  split <;> rename_i g <;> change FrameCursor.step p hn = _ at g <;> rw [he] at g <;> cases g
  cases loop k (pack a).1 (packed a) <;> rfl

end FlatnessBits.FrameGate

namespace FlatnessBits.FrameGate
open FrameLedger LiftPath BranchTape ResidualStorage SystemReader
open MarkerQueue (Packet packet)
variable {k : ℕ}

def tag : Sum Bits Bits → Bits × ℕ
  | .inl bs => mark false bs
  | .inr bs => mark true bs

theorem valid {y : Sum Bits Bits} (h : WireStart.Good k y) : Valid k (tag y).1 := by
  cases y with
  | inl bs => exact terminal_ok k bs
  | inr bs => exact queue_ok (k:=k) ⟨bs,h⟩

def launch (k : ℕ) (y : Sum Bits Bits) (h : WireStart.Good k y) (t : ℕ) :=
  let w := tag y
  (loop k w.1 (valid h)).map fun z ↦ (z.1,t+w.2+z.2)

def resume (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a) :
    Option (Bits × ℕ) :=
  match he : FrameCursor.seed a.toList with
  | none => none
  | some (y,t) => launch s.n y (FrameCursor.seed_good s a ha he) t

def start (s : Input) (xs : Bits) (h : xs = s.encode) : Option (Bits × ℕ) :=
  match he : DirectInitial.initial s.A s.b xs h with
  | none => none
  | some (a,t) => (resume s a (WireStart.legal s xs h he)).map fun v ↦ (v.1,t+v.2)

def solve (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Option (Bits × ℕ) :=
  let z := DirectHeader.systemInput k xs h
  (start z.1 xs (by
    obtain ⟨s,rfl,hs⟩ := h
    simp only [z,DirectHeader.decoded s k hs])).map (fun a ↦ (a.1,z.2+a.2))

end FlatnessBits.FrameGate

namespace FlatnessBits.FrameGate
open FrameLedger
open MarkerQueue (Packet)
open BatchLoop (Action)
variable {k : ℕ}

theorem single {p : Packet k} {a : Action k} {t : ℕ} {x : Event}
    (h : Observed p a t x) :
    ∃ (hn : p.val ≠ []) (u : ℕ), FrameCursor.step p hn = some (a,u) ∧ t = 4+u := by
  have ht := h.1
  obtain ⟨hn,_⟩ := h.2.2
  rw [nonempty _ hn] at ht
  obtain ⟨⟨b,u⟩,hb,e⟩ := Option.map_eq_some_iff.mp ht
  cases e
  exact ⟨hn,u,hb,rfl⟩


/-- The final transition also works when run by the standard machine alone. -/
def Finishes (bs : Bits) (r : ℕ) : Prop :=
  (bs = [true] ∧ r = 0) ∨ r = 7+2*bs.length

theorem writes {bs : Bits} {r : ℕ} (h : Finishes bs r) :
    ∃ ys c, (ys = [true] ∨ ys = false::bs) ∧ c ≤ 2*bs.length+4 ∧
      FlatnessBits.run code ys c = some (bs,c) := by
  rcases h with ⟨rfl,rfl⟩ | hr
  · exact ⟨_,4,Or.inl rfl,by decide,empty_run⟩
  · exact ⟨_,_,Or.inr rfl,by omega,terminal_run bs⟩

theorem execute {p : Packet k} {bs : Bits} {t : ℕ} {xs : List Event}
    (h : History p bs t xs) :
    ∃ v r, loop k (true::p.val) (queue_ok p) = some (bs,v) ∧
      Finishes bs r ∧ v+4 = t+2*xs.length+r ∧ t ≤ v+2 := by
  induction h with
  | empty p hp =>
    have g : ∀ ys : Bits, ys = [] → ∀ h : Valid k (true::ys), loop k (true::ys) h =
        some ([true],4) := by
      intro ys e;subst ys;exact reject
    exact ⟨4,0,g _ hp _,Or.inl ⟨rfl,rfl⟩,by decide,by decide⟩
  | found p bs t x he =>
    obtain ⟨hn,u,hu,rfl⟩ := single he
    rw [update p hn hu]
    refine ⟨4+u+2+(2*bs.length+3),7+2*bs.length,?_,Or.inr rfl,?_,by omega⟩
    · change ((loop k (false::bs) (terminal_ok _ _)).map fun y ↦ (y.1,4+u+2+y.2)) = _
      rw [halt];rfl
    · simp only [List.length_cons,List.length_nil];omega
  | next p q bs u t x xs he _ ih =>
    obtain ⟨hn,j,hj,rfl⟩ := single he
    obtain ⟨v,r,hv,hr,hl,hb⟩ := ih
    rw [update p hn hj]
    refine ⟨4+j+2+v,r,?_,hr,?_,by omega⟩
    · change ((loop k (true::q.val) (queue_ok q)).map fun y ↦ (y.1,4+j+2+y.2)) = _
      rw [hv];rfl
    · rw [List.length_cons];omega

end FlatnessBits.FrameGate

namespace FlatnessBits.FrameGate
open FrameLedger LiftPath BranchTape ResidualStorage SystemReader FrontierWeight Polynomial
open MarkerQueue (Packet packet)
variable {k : ℕ}

theorem entered (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a)
    {y : Sum Bits Bits} {t : ℕ} (h : FrameCursor.seed a.toList = some (y,t)) :
    resume s a ha = launch s.n y (FrameCursor.seed_good s a ha h) t := by
  rw [resume]
  split <;> rename_i he <;> rw [h] at he <;> cases he
  rfl

theorem cost (s : Input) (a : Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a)
    {bs : Bits} {u : ℕ} {xs : List Event} (h : Issued a.toList bs u xs) :
    ∃ v r, resume s a ha = some (bs,v) ∧ Finishes bs r ∧ v+4 = u+2*xs.length+r ∧ u ≤ v := by
  cases h with
  | found t he =>
    rw [entered s a ha he]
    refine ⟨u+2+(2*bs.length+3),7+2*bs.length,?_,Or.inr rfl,?_,by omega⟩
    · change ((loop s.n (false::bs) (terminal_ok _ _)).map fun y ↦ (y.1,u+2+y.2)) = _
      rw [halt];rfl
    · simp only [List.length_cons,List.length_nil];omega
  | queued t i xs hl he hh =>
    obtain ⟨j,r,hj,hr,hlow,hhigh⟩ := execute hh
    rw [entered s a ha he]
    refine ⟨t+2+j,r,?_,hr,?_,by omega⟩
    · change ((loop s.n (true::(packet a.toList hl).val) (queue_ok _)).map
        fun y ↦ (y.1,t+2+y.2)) = _
      rw [hj];rfl
    · rw [List.length_cons];omega

theorem written (s : Input) (hs : s.n ≤ k) {a : Answer s.n} {t v : ℕ} {bs : Bits}
    (h : DirectInitial.initial s.A s.b s.encode rfl = some (a,t))
    (hv : resume s a (WireStart.legal _ _ _ h) = some (bs,v)) :
    solve k s.encode ⟨s,rfl,hs⟩ = some (bs,MarkerHeader.cost s+(t+v)) := by
  simp only [solve,DirectHeader.decoded s k hs]
  rw [start]
  split <;> rename_i he <;> rw [h] at he <;> cases he
  rw [hv]
  rfl

theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z a t u v r xs,
    DirectInitial.initial A b (system A b) rfl = some (a,t) ∧
    Issued a.toList (TapeReplay.encode z) u xs ∧
    solve k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ =
      some (TapeReplay.encode z,MarkerHeader.cost ⟨m,k,A,b⟩+(t+v)) ∧
    TapeEnd.valid A b z ∧ xs.length ≤ weight k + 2 ∧
    Finishes (TapeReplay.encode z) r ∧ v+4 = u+2*xs.length+r ∧
    u ≤ v ∧ v ≤ u + 3*xs.length + 2*(TapeReplay.encode z).length + 3 ∧
    (system A b).length + t + 2*(encode a.toList).length + work xs + 3*xs.length <
      MarkerHeader.cost ⟨m,k,A,b⟩+(t+v) ∧
    MarkerHeader.cost ⟨m,k,A,b⟩+(t+v) + (TapeReplay.encode z).length ≤
      f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := input_to_output k
  refine ⟨3*p + C (3*(weight k+2)+3),?_⟩
  intro m A b
  obtain ⟨z,a,t,u,xs,hi,hh,_,hz,hl,hb,hc⟩ := hp A b
  let s : Input := ⟨m,k,A,b⟩
  obtain ⟨v,r,hv,hr,eq,lv⟩ := cost s a (WireStart.legal s s.encode rfl hi) hh
  have hmax : r ≤ 7+2*(TapeReplay.encode z).length := by
    rcases hr with ⟨_,e⟩ | e <;> omega
  refine ⟨z,a,t,u,v,r,xs,hi,hh,written s le_rfl hi hv,hz,hl,hr,eq,lv,by omega,by omega,?_⟩
  rw [eval_add,eval_mul,eval_ofNat,eval_C]
  omega

end FlatnessBits.FrameGate

namespace FlatnessBits.FrameGate
open FrameLedger SystemReader

theorem last_paid {k : ℕ} {rs : BranchTape.Queue k} {bs : Bits} {u : ℕ} {xs : List Event}
    (h : Issued rs bs u xs) : bs.length ≤ work xs := by
  obtain ⟨_,_,ys,x,rfl,rfl⟩ := ledger h
  simp only [work,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    List.map_nil,List.sum_nil,Event.weight]
  omega

theorem result (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z t,
    solve k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode z,t) ∧
    TapeEnd.valid A b z ∧ (system A b).length + (TapeReplay.encode z).length < t ∧
    t + (TapeReplay.encode z).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨f,hf⟩ := certified k
  refine ⟨f,?_⟩
  intro m A b
  obtain ⟨z,a,t,u,v,r,xs,_,hh,he,hz,_,_,_,_,_,hmin,hmax⟩ := hf A b
  have h := last_paid hh
  exact ⟨z,_,he,hz,by omega,hmax⟩

end FlatnessBits.FrameGate

namespace FlatnessBits.FrameGate
open SystemReader
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem negative_iff :
    (∃ t, solve n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some ([true],t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) := by
  obtain ⟨_,hp⟩ := result n
  obtain ⟨a,t,ht,ha,_⟩ := hp A b
  cases a with
  | none => exact iff_of_true ⟨t,ht⟩ ha
  | some x =>
    have hf : contains_integral_point (rational_matrix_polyhedron A b) :=
      contains_integral_point_iff.mpr ⟨x,ha⟩
    simp [ht,TapeReplay.encode,hf]

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, solve n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some (false :: vector z,t) := by
  obtain ⟨_,hp⟩ := result n
  obtain ⟨a,t,ht,ha,_⟩ := hp A b
  cases a with
  | none => exact ((negative_iff A b).mp ⟨t,ht⟩ hf).elim
  | some x =>
    refine ⟨x,⟨ha,t,ht⟩,?_⟩
    rintro z ⟨_,u,hu⟩
    exact vector_injective (List.cons.inj (Prod.mk.inj (Option.some.inj
      (hu.symm.trans ht))).1).2

end FlatnessBits.FrameGate

namespace FlatnessBits.FrameGate
open MarkerQueue (Packet)
open BatchLoop (Action)
open StackExit
variable {k : ℕ}

/-- At the boundary between steps both the tag insertion and the
subsequent dispatch are checked against the bit machine. -/
def Tagged (b : Bool) (ys xs : Bits) (t : ℕ) : Prop :=
  trace markCode t ⟨if b then 1 else 0,ys,[],[]⟩ = some (⟨2,xs,[],[]⟩,t)

theorem pushed (b : Bool) (ys : Bits) : Tagged b ys (mark b ys).1 (mark b ys).2 := by
  cases b <;> rfl

def Marked (a : Action k) (xs : Bits) (t : ℕ) :=
  match a with
  | .found bs => Tagged false bs xs t
  | .next p => Tagged true p.val xs t

theorem tagged (a : Action k) : Marked a (pack a).1 (pack a).2 := by
  cases a with
  | found bs => exact pushed false bs
  | next p => exact pushed true p.val

/-- The first and last inputs to the gate are retained. Costs include the
intervening step subtotals, and every pass through both small programs. -/
inductive Walk (k : ℕ) : Bits → Bits → ℕ → Bits → ℕ → Prop
  | stop (xs bs : Bits) (c : ℕ)
      (he : trace code c ⟨0,xs,[],[]⟩ = some (⟨8,[],[],bs.reverse⟩,c)) :
      Walk k xs bs c xs c
  | more (xs ys : Bits) (p : Packet k) (hn : p.val ≠ []) (a : Action k)
      (i u j : ℕ) (bs : Bits) (t : ℕ) (zs : Bits) (c : ℕ)
      (hread : trace code i ⟨0,xs,[],[]⟩ = some (⟨9,p.val,[],[]⟩,i))
      (hstep : FrameCursor.step p hn = some (a,u))
      (hwrite : Marked a ys j)
      (later : Walk k ys bs t zs c) : Walk k xs bs (i+u+j+t) zs c

theorem dispatch_trace {xs bs : Bits} {t : ℕ} (h : route xs = some (.inl bs,t)) :
    trace code t ⟨0,xs,[],[]⟩ = some (⟨8,[],[],bs.reverse⟩,t) := by
  match xs with
  | [] => rw [invalid] at h;cases h
  | false::ys => rw [done] at h;cases h;exact terminal _
  | [true] => rw [exhausted] at h;cases h;exact empty_queue
  | true::b::ys => rw [busy (List.cons_ne_nil b ys)] at h;cases h

theorem walk {xs bs : Bits} {t : ℕ} (h : Valid k xs) (he : loop k xs h = some (bs,t)) :
    ∃ zs c, Walk k xs bs t zs c := by
  rw [loop] at he
  split at he
  · contradiction
  · rename_i y i hy
    cases he
    exact ⟨_,_,.stop _ _ _ (dispatch_trace hy)⟩
  · rename_i ys i hi
    dsimp only at he
    split at he
    · contradiction
    · rename_i a u hu
      obtain ⟨⟨_,v⟩,hv,eq⟩ := Option.bind_eq_some_iff.mp he
      cases eq
      obtain ⟨zs,c,hc⟩ := walk (packed a) hv
      obtain ⟨hl,hn,ex,ei⟩ := restore_queue h hi
      refine ⟨zs,c,.more _ _ ⟨ys,hl⟩ hn a i u _ _ v _ _ ?_ hu (tagged a) hc⟩
      change trace code i ⟨0,xs,[],[]⟩ = some (⟨9,ys,[],[]⟩,i)
      rw [ex,ei]
      obtain ⟨b,l,rfl⟩ := List.exists_cons_of_ne_nil hn
      exact restore b l
termination_by rank xs h
decreasing_by solve_by_elim [advance]

theorem exact_fuel {xs bs zs : Bits} {t c : ℕ} (h : Walk k xs bs t zs c) :
    c ≤ t ∧ ∀ f, FlatnessBits.run code zs f = if c ≤ f then some (bs,c) else none := by
  induction h with
  | stop xs bs c he =>
    have hc : FlatnessBits.run code xs c = some (bs,c) := by
      simpa only [FlatnessBits.run,List.reverse_reverse] using projects he
    refine ⟨le_rfl,?_⟩
    intro f
    split
    · rename_i hf
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hf
      exact stable hc d
    · rename_i hf
      cases hv : FlatnessBits.run code xs f with
      | none => rfl
      | some a =>
        have e := run_unique hv hc
        subst a
        exact (hf (cost_bounds hv).2.1).elim
  | more _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ⟨by have := ih.1;omega,ih.2⟩

end FlatnessBits.FrameGate

namespace FlatnessBits.FrameGate
open FrameLedger SystemReader

def Starts (y : Sum Bits Bits) (xs : Bits) (i : ℕ) :=
  match y with
  | .inl bs => Tagged false bs xs i
  | .inr bs => Tagged true bs xs i

theorem first (y : Sum Bits Bits) : Starts y (tag y).1 (tag y).2 := by
  cases y with
  | inl bs => exact pushed false bs
  | inr bs => exact pushed true bs

/-- Link the physical gate inputs to the original rational system. Only
the two gate programs are fully charged here. The initial reduction and
the queue step still contribute instruction subtotals. -/
theorem checked (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ),
    ∃ z a d y u xs i t zs c,
      DirectInitial.initial A b (system A b) rfl = some (a,d) ∧
      FrameCursor.seed a.toList = some (y,u) ∧ Starts y xs i ∧
      Walk k xs (TapeReplay.encode z) t zs c ∧
      (∀ fuel, FlatnessBits.run code zs fuel =
        if c ≤ fuel then some (TapeReplay.encode z,c) else none) ∧
      solve k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ =
        some (TapeReplay.encode z,MarkerHeader.cost ⟨m,k,A,b⟩+(d+(u+i+t))) ∧
      TapeEnd.valid A b z ∧
      (system A b).length + (TapeReplay.encode z).length <
        MarkerHeader.cost ⟨m,k,A,b⟩+(d+(u+i+t)) ∧
      MarkerHeader.cost ⟨m,k,A,b⟩+(d+(u+i+t)) + (TapeReplay.encode z).length ≤
        f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨f,hf⟩ := result k
  refine ⟨f,?_⟩
  intro m A b
  obtain ⟨z,w,hw,hz,hmin,hmax⟩ := hf A b
  let s : Input := ⟨m,k,A,b⟩
  have orig := hw
  change solve k s.encode ⟨s,rfl,le_rfl⟩ = some (TapeReplay.encode z,w) at hw
  simp only [solve,DirectHeader.decoded s k le_rfl] at hw
  obtain ⟨⟨_,v⟩,hv,ev⟩ := Option.map_eq_some_iff.mp hw
  cases ev
  rw [start] at hv
  split at hv
  · contradiction
  · rename_i a d hd
    obtain ⟨⟨_,j⟩,hj,ej⟩ := Option.map_eq_some_iff.mp hv
    cases ej
    rw [resume] at hj
    split at hj
    · contradiction
    · rename_i y u hu
      simp only [launch] at hj
      obtain ⟨⟨_,t⟩,ht,et⟩ := Option.map_eq_some_iff.mp hj
      cases et
      obtain ⟨zs,c,hc⟩ := walk _ ht
      exact ⟨z,a,d,y,u,_,_,t,zs,c,hd,hu,first y,hc,(exact_fuel hc).2,orig,hz,hmin,hmax⟩

end FlatnessBits.FrameGate
