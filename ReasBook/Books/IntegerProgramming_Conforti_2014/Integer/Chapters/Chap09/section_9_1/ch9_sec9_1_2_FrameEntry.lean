/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameGate

/-! Enter the fixed gate at the appropriate instruction. The tag lives
in the entry address, so the push, halt and tag read can be omitted. -/
namespace FlatnessBits.FrameEntry
open FrameGate StackExit
open MarkerQueue (Packet)
open BatchLoop (Action)
variable {k : ℕ}

def entry (b : Bool) := if b then 4 else 1

theorem strip {b : Bool} {ys xs : Bits} {i f : ℕ} {s : Config}
    (h : Tagged b ys xs i)
    (he : trace code f ⟨0,xs,[],[]⟩ = some (s,f)) :
    ∃ v, i+f = v+3 ∧ trace code v ⟨entry b,ys,[],[]⟩ = some (s,v) := by
  have eq : xs = b::ys ∧ i = 2 := by
    match i with
    | 0 => contradiction
    | 1 => cases b <;> cases h
    | j+2 =>
      have e : trace markCode (j+2) ⟨if b then 1 else 0,ys,[],[]⟩ =
          some (⟨2,b::ys,[],[]⟩,2) := by cases b <;> rfl
      unfold Tagged at h
      rw [e] at h
      cases h
      exact ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := eq
  cases f with
  | zero => contradiction
  | succ f =>
    have e : trace code (f+1) ⟨0,b::ys,[],[]⟩ =
        bump (trace code f ⟨entry b,ys,[],[]⟩) := by cases b <;> rfl
    rw [e,bump] at he
    obtain ⟨⟨_,v⟩,hv,g⟩ := Option.bind_eq_some_iff.mp he
    cases g
    exact ⟨f,by omega,hv⟩

def state : Action k → Bool × Bits
  | .found bs => (false,bs)
  | .next p => (true,p.val)

theorem state_ok {a : Action k} {xs : Bits} {i : ℕ} (h : Marked a xs i) :
    Tagged (state a).1 (state a).2 xs i := by cases a <;> exact h

inductive Steps (k : ℕ) : Bool → Bits → Bits → ℕ → ℕ → Prop
  | done (b : Bool) (ys bs : Bits) (v : ℕ)
      (he : trace code v ⟨entry b,ys,[],[]⟩ = some (⟨8,[],[],bs.reverse⟩,v)) :
      Steps k b ys bs v 1
  | next (b : Bool) (ys : Bits) (p : Packet k) (hn : p.val ≠ []) (a : Action k)
      (i u : ℕ) (bs : Bits) (t n : ℕ)
      (hread : trace code i ⟨entry b,ys,[],[]⟩ = some (⟨9,p.val,[],[]⟩,i))
      (hstep : FrameCursor.step p hn = some (a,u))
      (later : Steps k (state a).1 (state a).2 bs t n) :
      Steps k b ys bs (i+u+t) (n+1)

theorem shorten {b : Bool} {ys xs bs zs : Bits} {i t c : ℕ}
    (hm : Tagged b ys xs i) (h : Walk k xs bs t zs c) :
    ∃ v n, Steps k b ys bs v n ∧ i+t = v+3*n ∧ 0 < n := by
  induction h generalizing b ys i with
  | stop xs bs c he =>
    obtain ⟨v,hv,hf⟩ := strip hm he
    exact ⟨v,1,.done _ _ _ _ hf,by omega,by decide⟩
  | more xs ts p hn a l u j bs t zs c hr hs hw _ ih =>
    obtain ⟨v,hv,hf⟩ := strip hm hr
    obtain ⟨w,n,hg,eq,_⟩ := ih (state_ok hw)
    exact ⟨v+u+w,n+1,.next _ _ p hn a v u _ _ _ hf hs hg,by omega,by omega⟩

end FlatnessBits.FrameEntry

namespace FlatnessBits.FrameEntry
open StackExit
open FrameGate (code Valid terminal_ok queue_ok)
open MarkerQueue (Packet Live)
open BatchLoop (Action)
variable {k : ℕ}

theorem finished (b : Bool) (ys : Bits) :
    TotalRun.Terminates code ⟨entry b,ys,[],[]⟩ := by
  cases b with
  | false => exact ⟨_,by rw [show entry false = 1 from rfl,projects (FrameGate.copy ys [])];rfl⟩
  | true =>
    cases ys with
    | nil => exact ⟨3,rfl⟩
    | cons a ys => exact ⟨3,by cases a <;> rfl⟩

def gate (b : Bool) (ys : Bits) : Config × ℕ :=
  follow code ⟨entry b,ys,[],[]⟩ (finished b ys) 0

theorem returns {b : Bool} {ys : Bits} {s : Config} {t : ℕ}
    (he : trace code t ⟨entry b,ys,[],[]⟩ = some (s,t)) : gate b ys = (s,t) := by
  rw [gate,agrees _ he,Nat.zero_add]

theorem nonempty {b : Bool} {ys : Bits} (h : Valid k (b::ys))
    (he : (gate b ys).1.pc ≠ 8) :
    b = true ∧ Live k ys ∧ ys ≠ [] ∧ (gate b ys).1.left = ys := by
  cases b with
  | false =>
    have e : gate false ys = (⟨8,[],[],ys.reverse++[]⟩,2*ys.length+2) :=
      returns (FrameGate.copy ys [])
    rw [e] at he
    exact (he rfl).elim
  | true =>
    cases ys with
    | nil =>
      have e : gate true [] = (⟨8,[],[],[true]⟩,3) := returns rfl
      rw [e] at he
      exact (he rfl).elim
    | cons a ys =>
      have e : gate true (a::ys) = (⟨9,a::ys,[],[]⟩,3) := by
        apply returns
        cases a <;> rfl
      exact ⟨rfl,h _ rfl,List.cons_ne_nil _ _,by rw [e]⟩

def packet {b : Bool} {ys : Bits} (h : Valid k (b::ys)) (he : (gate b ys).1.pc ≠ 8) :
    Packet k :=
  ⟨(gate b ys).1.left,by rw [(nonempty h he).2.2.2];exact (nonempty h he).2.1⟩

theorem present {b : Bool} {ys : Bits} (h : Valid k (b::ys))
    (he : (gate b ys).1.pc ≠ 8) : (packet h he).val ≠ [] := by
  change (gate b ys).1.left ≠ []
  rw [(nonempty h he).2.2.2];exact (nonempty h he).2.2.1

theorem valid (a : Action k) : Valid k ((state a).1::(state a).2) := by
  cases a with
  | found bs => exact terminal_ok _ _
  | next p => exact queue_ok p

theorem smaller {b : Bool} {ys : Bits} (h : Valid k (b::ys))
    (he : (gate b ys).1.pc ≠ 8) {a : Action k} {u : ℕ}
    (hs : FrameCursor.step (packet h he) (present h he) = some (a,u)) :
    FrameGate.rank _ (valid a) < FrameGate.rank _ h := by
  have hx := (nonempty h he).1
  subst b
  have eq : packet h he = (⟨ys,h _ rfl⟩ : Packet k) :=
    Subtype.ext (nonempty h he).2.2.2
  change _ < LiveGuard.measure (k:=k) ⟨ys,h _ rfl⟩ + 1
  rw [← eq]
  cases a with
  | found bs => exact Nat.zero_lt_succ _
  | next p =>
    have ht : FrameCursor.tick (packet h he) = some (some (.next p),4+u) := by
      rw [FrameLedger.nonempty _ (present h he),hs];rfl
    exact Nat.succ_lt_succ (FrameCursor.descends ht)

def loop (k : ℕ) (b : Bool) (ys : Bits) (h : Valid k (b::ys)) : Option (Bits × ℕ) :=
  let g := gate b ys
  if he : g.1.pc = 8 then
    some (g.1.written.reverse,g.2)
  else
    match _hs : FrameCursor.step (packet h he) (present h he) with
    | none => none
    | some (a,u) =>
      (loop k (state a).1 (state a).2 (valid a)).map fun z ↦ (z.1,g.2+u+z.2)
termination_by FrameGate.rank _ h
decreasing_by exact smaller h he _hs

end FlatnessBits.FrameEntry

namespace FlatnessBits.FrameEntry
open FrameGate (Valid)
open SystemReader

theorem realize {k t n : ℕ} {b : Bool} {ys bs : Bits} (hh : Steps k b ys bs t n)
    (h : Valid k (b::ys)) : loop k b ys h = some (bs,t) := by
  induction hh with
  | done b ys bs v he =>
    have eq := returns he
    rw [loop]
    rw [dif_pos (by rw [eq]),eq,List.reverse_reverse]
  | next b ys p hn a i u bs t n hr hs _ ih =>
    have eq := returns hr
    have he : (gate b ys).1.pc ≠ 8 := by rw [eq];exact (by decide : (9:ℕ) ≠ 8)
    have ep : packet h he = p := Subtype.ext (by change (gate b ys).1.left = _;rw [eq])
    have hc : FrameCursor.step (packet h he) (present h he) = some (a,u) := by
      subst p
      exact hs
    rw [loop]
    rw [dif_neg he]
    split <;> rename_i e <;> rw [hc] at e <;> cases e
    rw [ih,eq];rfl

def input : Sum Bits Bits → Bool × Bits
  | .inl bs => (false,bs)
  | .inr ys => (true,ys)

theorem initial {k : ℕ} {y : Sum Bits Bits} (h : WireStart.Good k y) :
    Valid k ((input y).1::(input y).2) := by
  cases y with
  | inl bs => exact FrameGate.terminal_ok _ _
  | inr ys => exact FrameGate.queue_ok (k:=k) ⟨ys,h⟩

def resume (s : Input) (a : LiftPath.Answer s.n) (ha : GlobalDescent.Reduced s.A s.b a) : Option (Bits × ℕ) :=
  match he : FrameCursor.seed a.toList with
  | none => none
  | some (y,t) =>
    (loop s.n (input y).1 (input y).2 (initial (FrameCursor.seed_good s a ha he))).map
      fun z ↦ (z.1,t+z.2)

end FlatnessBits.FrameEntry

namespace FlatnessBits.FrameEntry
open SystemReader StackExit LiftPath
variable {k : ℕ}

theorem writes {t n : ℕ} {b : Bool} {ys bs : Bits} (hh : Steps k b ys bs t n) :
    bs.length < t := by
  induction hh with
  | done b ys bs v he =>
    simpa only [List.reverse_reverse,List.length_nil,Nat.zero_add] using
      (cost_bounds (projects he)).2.2
  | next _ _ _ _ _ _ _ _ _ _ _ _ _ ih => omega

theorem start_tag {y : Sum Bits Bits} {xs : Bits} {i : ℕ}
    (hh : FrameGate.Starts y xs i) :
    FrameGate.Tagged (input y).1 (input y).2 xs i := by cases y <;> exact hh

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

theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z w n,
    solve k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode z,w) ∧
    FrameGate.solve k (system A b) ⟨⟨m,k,A,b⟩,rfl,le_rfl⟩ = some (TapeReplay.encode z,w+3*n) ∧
    TapeEnd.valid A b z ∧ 0 < n ∧ (system A b).length + (TapeReplay.encode z).length < w ∧
    w+3*n + (TapeReplay.encode z).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨f,hf⟩ := FrameGate.checked k
  refine ⟨f,?_⟩
  intro m A b
  obtain ⟨z,a,d,y,u,xs,i,t,zs,c,hd,hu,hm,hw,_,ho,hz,_,hb⟩ := hf A b
  obtain ⟨v,n,hv,eq,hn⟩ := shorten (start_tag hm) hw
  let s : Input := ⟨m,k,A,b⟩
  have ha := WireStart.legal s s.encode rfl hd
  have hr : resume s a ha = some (TapeReplay.encode z,u+v) := by
    rw [resume]
    split <;> rename_i he <;> rw [hu] at he <;> cases he
    rw [realize hv];rfl
  have hw' := written s le_rfl hd hr
  have he : MarkerHeader.cost s+(d+(u+i+t)) =
      MarkerHeader.cost s+(d+(u+v))+3*n := by omega
  rw [he] at ho hb
  have hp : (system A b).length < MarkerHeader.cost s := PackedLeaf.system_paid s
  have hs := writes hv
  exact ⟨z,_,n,hw',ho,hz,hn,by omega,hb⟩

end FlatnessBits.FrameEntry
