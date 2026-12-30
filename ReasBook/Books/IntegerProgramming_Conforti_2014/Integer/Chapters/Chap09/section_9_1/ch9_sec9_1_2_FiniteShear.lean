/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OperandShear
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemFrames
/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! The same transitions as ChainSteps and ChainRun with an absolute
continuation. Only fetch changes. A continuation may jump to address 0. -/
namespace FlatnessBits.BackEdge
open ProgramChain

def link (p q : Program) := preamble p ++ q

theorem lookup {p : Program} (q : Program) {j : ℕ} {i : Instr} (h : p[j]? = some i)
    (k : ℕ) (hk : k < 13) :
    (link p q)[base j + k]? = some (cell (base j) (base p.length) i k) := by
  have hj : j < p.length := List.getElem?_eq_some_iff.mp h |>.choose
  have hl : base j + k < (preamble p).length := by rw [size]; unfold base; omega
  rw [link,List.getElem?_append_left hl]
  have he := ProgramChain.fetch [] h k hk
  rw [chain,List.getElem?_append_left hl] at he
  exact he

variable {p : Program} (q : Program) {j k : ℕ} {b : Bool}

theorem raw_insert (h : p[j]? = some (.emit b k)) (l r w : Bits) :
    Steps (link p q) (state (base j+1) l (pack r w))
      (state (base j+8) l (pack r (b::w))) (8*r.length+3) := by
  have f := lookup q h
  induction r generalizing l with
  | nil =>
    refine step (f 1 (by decide)) rfl ?_
    refine step (f 6 (by decide)) rfl ?_
    exact step (f 7 (by decide)) rfl stop
  | cons a r ih =>
    rw [List.length_cons,show 8*(r.length+1)+3 = 8*r.length+3+4+4 by omega]
    refine step (f 1 (by decide)) rfl ?_
    cases a
    · refine step (f 2 (by decide)) rfl ?_
      refine step (f 3 (by decide)) rfl ?_
      refine step (f 5 (by decide)) rfl ?_
      refine join (n := 8*r.length+3) (k := 4) (ih (true::false::l)) ?_
      refine step (f 8 (by decide)) rfl ?_
      refine step (f 9 (by decide)) rfl ?_
      refine step (f 10 (by decide)) rfl ?_
      exact step (f 12 (by decide)) rfl stop
    · refine step (f 2 (by decide)) rfl ?_
      refine step (f 4 (by decide)) rfl ?_
      refine step (f 5 (by decide)) rfl ?_
      refine join (n := 8*r.length+3) (k := 4) (ih (true::true::l)) ?_
      refine step (f 8 (by decide)) rfl ?_
      refine step (f 9 (by decide)) rfl ?_
      refine step (f 11 (by decide)) rfl ?_
      exact step (f 12 (by decide)) rfl stop

theorem raw_emit (h : p[j]? = some (.emit b k)) (l r w : Bits) :
    Steps (link p q) (state (base j) l (pack r w))
      (state (base k) l (pack r (b::w))) (8*r.length+5) := by
  refine step (lookup q h 0 (by decide)) rfl ?_
  refine join (n := 8*r.length+3) (k := 1) (raw_insert q h (false::l) r w) ?_
  exact step (lookup q h 8 (by decide)) rfl stop

theorem raw_cleanup (h : p[j]? = some .halt) (l r : Bits) :
    Steps (link p q) (state (base j) l r)
      (state (base j+1) [] r) (l.length+1) := by
  induction l with
  | nil => exact step (lookup q h 0 (by decide)) rfl stop
  | cons a l ih => cases a <;> exact step (lookup q h 0 (by decide)) rfl ih

theorem raw_discard (h : p[j]? = some .halt) (r w : Bits) :
    Steps (link p q) (state (base j+1) [] (pack r w))
      (state (base j+3) [] w) (2*r.length+1) := by
  induction r with
  | nil => exact step (lookup q h 1 (by decide)) rfl stop
  | cons a r ih =>
    rw [List.length_cons,show 2*(r.length+1)+1 = 2*r.length+1+2 by omega]
    refine step (lookup q h 1 (by decide)) rfl ?_
    cases a <;> exact step (lookup q h 2 (by decide)) rfl ih

theorem raw_reverse (h : p[j]? = some .halt) (w l : Bits) :
    Steps (link p q) (state (base j+3) l w)
      (state (base p.length) (w.reverse ++ l) []) (2*w.length+1) := by
  induction w generalizing l with
  | nil => exact step (lookup q h 3 (by decide)) rfl stop
  | cons a w ih =>
    rw [List.length_cons,show 2*(w.length+1)+1 = 2*w.length+1+2 by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    cases a
    · refine step (lookup q h 3 (by decide)) rfl ?_
      exact step (lookup q h 4 (by decide)) rfl (ih _)
    · refine step (lookup q h 3 (by decide)) rfl ?_
      exact step (lookup q h 5 (by decide)) rfl (ih _)

theorem raw_finish (h : p[j]? = some .halt) (l r w : Bits) :
    Steps (link p q) (state (base j) l (pack r w))
      (state (base p.length) w.reverse []) (l.length+2*r.length+2*w.length+3) := by
  have hx := join (join (raw_cleanup q h l (pack r w)) (raw_discard q h r w)) (raw_reverse q h w [])
  rw [List.append_nil] at hx
  convert hx using 1
  omega

theorem raw_instruction {s t : Config} {i : Instr}
    (hi : p[s.pc]? = some i) (ha : advance s i = some t) :
    Steps (link p q) (encode s) (encode t) (ticks s i) := by
  rcases s with ⟨j,l,r,w⟩
  change p[j]? = some i at hi
  have f := lookup q hi
  cases i with
  | halt => contradiction
  | emit b k =>
    cases ha
    exact raw_emit q hi l r w
  | push side b k =>
    cases side
    · cases ha
      exact step (f 0 (by decide)) rfl stop
    · cases ha
      refine step (f 0 (by decide)) rfl ?_
      exact step (f 1 (by decide)) rfl stop
  | pop side e z o =>
    cases side
    · cases l with
      | nil => cases ha; exact step (f 0 (by decide)) rfl stop
      | cons a l => cases a <;> cases ha <;> exact step (f 0 (by decide)) rfl stop
    · cases r with
      | nil =>
        cases ha
        refine step (f 0 (by decide)) rfl ?_
        exact step (f 1 (by decide)) rfl stop
      | cons a r =>
        cases a <;> cases ha <;> refine step (f 0 (by decide)) rfl ?_ <;>
          exact step (f 2 (by decide)) rfl stop

theorem raw_simulate {f c : ℕ} {s : Config} {y : Bits}
    (h : execute p f s = some (y, c)) :
    ∃ t, Steps (link p q) (encode s) (state (base p.length) y []) t ∧
      t ≤ allowance (space s) c := by
  induction f generalizing s c with
  | zero => contradiction
  | succ f ih =>
    cases hi : p[s.pc]? with
    | none => simp [execute,hi] at h
    | some i =>
      cases ha : advance s i with
      | none =>
        simp only [execute,hi,Option.bind_eq_bind,Option.bind_some,ha,Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        cases i with
        | halt =>
          refine ⟨_,raw_finish q hi s.left s.right s.written,?_⟩
          simp only [allowance,one_mul,space]
          omega
        | push side => cases side <;> contradiction
        | pop side => cases side <;> contradiction
        | emit => contradiction
      | some u =>
        cases hu : execute p f u with
        | none => simp [execute,hi,ha,hu] at h
        | some z =>
          obtain ⟨v,d⟩ := z
          simp only [execute,hi,Option.bind_eq_bind,Option.bind_some,ha,hu,Option.pure_def,
            Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨n,hn,hb⟩ := ih hu
          refine ⟨_,join (raw_instruction q hi ha) hn,?_⟩
          have hs := progress ha
          rw [allowance,Nat.succ_mul,Nat.add_comm (_ * _)]
          exact Nat.add_le_add ((ticks_bound s i).trans (by omega))
            (hb.trans (Nat.mul_le_mul_left d (by omega)))

end FlatnessBits.BackEdge

namespace FlatnessBits.Iterate
open ProgramChain BackEdge Polynomial

/-! A leading one restores the rest of the output as fresh input. A
leading zero commits the remaining output. All jumps, copies and the
last halt are counted by the machine. -/
def endCode (j : ℕ) : Program :=
  [.pop false (j+5) (j+1) 0, .pop false (j+4) (j+2) (j+3),
   .emit false (j+1), .emit true (j+1), .halt]

def code (p : Program) := link p (endCode (base p.length))

variable (p : Program)

theorem atEnd (k : ℕ) : (code p)[base p.length+k]? = (endCode (base p.length))[k]? := by
  rw [code,link,List.getElem?_append_right (by rw [size]; omega),size,Nat.add_sub_cancel_left]

theorem jump (flag : Bool) (xs : Bits) :
    Steps (code p) (state (base p.length) (flag::xs) [])
      (state (if flag then 0 else base p.length+1) xs []) 1 := by
  have h := atEnd p 0
  cases flag <;> exact step (i := .pop false (base p.length+5) (base p.length+1) 0) h rfl stop

theorem flush (xs acc : Bits) :
    execute (code p) (2*xs.length+2) ⟨base p.length+1,xs,[],acc⟩ =
      some (acc.reverse ++ xs,2*xs.length+2) := by
  have h : (code p)[base p.length+1]? =
      some (.pop false (base p.length+4) (base p.length+2) (base p.length+3)) := atEnd p 1
  induction xs generalizing acc with
  | nil =>
    have e : (code p)[base p.length+4]? = some .halt := atEnd p 4
    simp [execute,h,advance,e]
  | cons b xs ih =>
    have hs : Steps (code p) ⟨base p.length+1,b::xs,[],acc⟩
        ⟨base p.length+1,xs,[],b::acc⟩ 2 := by
      cases b
      · exact step h rfl (step (i := .emit false (base p.length+1)) (atEnd p 2) rfl stop)
      · exact step h rfl (step (i := .emit true (base p.length+1)) (atEnd p 3) rfl stop)
    have he := hs (ih (b::acc))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at he
    rw [List.length_cons,show 2*(xs.length+1)+2 = 2*xs.length+2+2 by omega]
    exact he

theorem pass {x y : Bits} {a f : ℕ} {flag : Bool}
    (h : run p x f = some (flag::y,a)) :
    ∃ t, Steps (code p) {left := x}
      (state (if flag then 0 else base p.length+1) y []) t ∧ t ≤ allowance x.length a+2 := by
  obtain ⟨t,ht,hb⟩ := raw_simulate (endCode (base p.length)) h
  have hs : Steps (code p) {left := x} (encode {left := x}) 1 :=
    step (i := .push true false (base 0)) rfl rfl stop
  change t ≤ allowance x.length a at hb
  exact ⟨_,join hs (join ht (jump p flag y)),by omega⟩

inductive Trace (p : Program) : Bits → Bits → ℕ → Prop
  | last {x y : Bits} {a f : ℕ} (h : run p x f = some (false::y,a)) : Trace p x y a
  | next {x y z : Bits} {a b f : ℕ} (h : run p x f = some (true::y,a))
      (rest : Trace p y z b) : Trace p x z (a+b)

def budget (l t : ℕ) := t*(8*(l+t)+9)+2

theorem trace_bound {x z : Bits} {t : ℕ} (h : Trace p x z t) :
    ∃ c, run (code p) x c = some (z,c) ∧ c ≤ budget x.length t := by
  induction h with
  | @last x y a f he =>
    obtain ⟨r,hr,hb⟩ := pass p he
    have hu : y.length < a := by
      have hh := (cost_bounds he).2.2
      simp at hh
      omega
    refine ⟨_,hr (flush p y []),?_⟩
    rw [allowance,Nat.mul_add] at hb
    rw [budget,Nat.mul_add]
    omega
  | @next x y z a b f he rest ih =>
    obtain ⟨r,hr,hb⟩ := pass p he
    obtain ⟨s,hs,hh⟩ := ih
    have hu : y.length < a := by
      have h' := (cost_bounds he).2.2
      simp at h'
      omega
    refine ⟨_,hr hs,?_⟩
    rw [budget,Nat.add_mul]
    rw [budget] at hh
    rw [allowance,Nat.mul_add] at hb
    have h₁ := Nat.mul_le_mul_left a (show 8*(x.length+a) ≤ 8*(x.length+(a+b)) by omega)
    have h₂ := Nat.mul_le_mul_left b
      (show 8*(y.length+b)+9 ≤ 8*(x.length+(a+b))+9 by omega)
    rw [Nat.mul_add a]
    omega

def routine (p : Program) (f : ℕ → ℕ) (hf : ∃ q : Polynomial ℕ, ∀ l, q.eval l = f l) :
    BitRoutine where
  code := code p
  fuel := fun l ↦ budget l (f l)
  polynomial := by
    obtain ⟨q,hq⟩ := hf
    exact ⟨q*(8*(X+q)+9)+2,fun l ↦ by
      simp only [budget,eval_add,eval_mul,eval_X,eval_ofNat,hq]⟩

theorem emits {f : ℕ → ℕ} (hf : ∃ q : Polynomial ℕ, ∀ l, q.eval l = f l)
    {x y : Bits} {t : ℕ} (h : Trace p x y t) (ht : t ≤ f x.length) :
    (routine p f hf).Emits x y := by
  obtain ⟨c,hc,hb⟩ := trace_bound p h
  refine ⟨c,run_mono hc (hb.trans ?_)⟩
  change budget x.length t ≤ budget x.length (f x.length)
  unfold budget
  gcongr

end FlatnessBits.Iterate

namespace FlatnessBits.FieldOps
open Binary Polynomial ProgramChain
def discard : BitRoutine :=
  ⟨[.halt],fun _ ↦ 1,1, fun n ↦ by simp⟩

def drop := BitRoutine.head false discard

theorem dropped (xs ys : Bits) : drop.Emits (frame xs ++ ys) ys := by
  have h : discard.Emits xs [] := ⟨1,rfl⟩
  exact BitRoutine.first false ys h

def peek : BitRoutine :=
  ⟨[.pop false 4 4 1,.pop false 4 2 3,.emit false 0,.emit true 0,.halt],
    fun n ↦ 3*n+2,3*X+2,fun n ↦ by simp⟩

theorem peeked (xs ys : Bits) : peek.Emits (frame xs ++ ys) xs := by
  have h (acc : Bits) :
      execute peek.code (3*xs.length+2) ⟨0,frame xs ++ ys,[],acc⟩ =
        some (acc.reverse ++ xs,3*xs.length+2) := by
    induction xs generalizing acc with
    | nil => rw [List.append_nil]; rfl
    | cons b xs ih =>
      have hs : Steps peek.code ⟨0,frame (b::xs) ++ ys,[],acc⟩
          ⟨0,frame xs ++ ys,[],b::acc⟩ 3 := by
        cases b <;> exact step rfl rfl (step rfl rfl (step rfl rfl stop))
      have e := hs (ih (b::acc))
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at e
      rw [List.length_cons,show 3*(xs.length+1)+2 = 3*xs.length+2+3 by omega]
      exact e
  refine ⟨_,run_mono (x := frame xs ++ ys) (p := peek.code)
    (f := 3*xs.length+2) (a := (xs,3*xs.length+2)) (h []) ?_⟩
  change 3*xs.length+2 ≤ 3*(frame xs ++ ys).length+2
  rw [List.length_append,SystemFrames.frame_length]
  omega

def zero : BitRoutine :=
  ⟨[.pop false 2 1 1,.emit false 0,.halt],fun n ↦ 2*n+2,2*X+2,fun n ↦ by simp⟩

theorem zeroed (xs : Bits) : zero.Emits xs (word xs.length 0) := by
  have h (acc : Bits) :
      execute zero.code (2*xs.length+2) ⟨0,xs,[],acc⟩ =
        some (acc.reverse ++ List.replicate xs.length false,2*xs.length+2) := by
    induction xs generalizing acc with
    | nil => rw [List.length_nil,List.replicate_zero,List.append_nil]; rfl
    | cons b xs ih =>
      have hs : Steps zero.code ⟨0,b::xs,[],acc⟩ ⟨0,xs,[],false::acc⟩ 2 := by
        cases b <;> exact step rfl rfl (step rfl rfl stop)
      have e := hs (ih (false::acc))
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at e
      rw [List.length_cons,List.replicate_succ,
        show 2*(xs.length+1)+2 = 2*xs.length+2+2 by omega]
      exact e
  rw [← StackProduct.zeros]
  exact ⟨_,h []⟩

def shiftLeft : BitRoutine :=
  ⟨doubleCode,doubleCost,2*X+2,fun n ↦ by simp [doubleCost]⟩

def sum : BitRoutine :=
  ⟨FrameAdder.code,FrameAdder.budget,3*X*X+4*X+2,fun n ↦ by simp [FrameAdder.budget]⟩

theorem summed (w : ℕ) (x y : ℤ) :
    sum.Emits (frame (word w x) ++ word w y) (word w (x+y)) := by
  have h := FrameAdder.add_word w x y
  rw [FrameAdder.add,word_length] at h
  refine ⟨_,run_mono h ?_⟩
  change FrameAdder.budget w ≤ FrameAdder.budget (frame (word w x) ++ word w y).length
  rw [List.length_append,word_length]
  unfold FrameAdder.budget
  gcongr <;> omega

def update : Bool → BitRoutine
  | false => shiftLeft.tail
  | true => OperandBundle.fork peek (shiftLeft.tail.seq sum)

theorem updated (w : ℕ) (y z : ℤ) (b : Bool) :
    (update b).Emits (frame (word w y) ++ word w z)
      (frame (word w y) ++ word w (2*z + if b then y else 0)) := by
  have h : shiftLeft.Emits (word w z) (word w (2*z)) := ⟨_,double_word w z⟩
  cases b with
  | false => simpa only [Bool.false_eq_true,if_false,add_zero] using BitRoutine.second (word w y) h
  | true =>
    rw [if_pos rfl,add_comm (2*z)]
    exact OperandBundle.paired (peeked _ _) (BitRoutine.chain (BitRoutine.second _ h) (summed _ _ _))

end FlatnessBits.FieldOps

namespace FlatnessBits.FieldBranch
open ProgramChain Polynomial Binary

def choose (p q : Program) : Program :=
  (.pop false 0 1 (1+p.length) :: p.map (shift 1)) ++ q.map (shift (1+p.length))

theorem select_run (p q : Program) (b : Bool) (x y : Bits) (f t : ℕ)
    (h : run (if b then q else p) x f = some (y,t)) :
    run (choose p q) (b::x) (f+1) = some (y,t+1) := by
  let pre : Program := [.pop false 0 1 (1+p.length)]
  cases b with
  | false =>
    have hh := (relocated pre p {left := x} f).trans h
    exact step (i := .pop false 0 1 (1+p.length)) rfl rfl stop
      (SignBranch.append (q.map (shift (1+p.length))) hh)
  | true =>
    let start := pre ++ p.map (shift 1)
    have hh := (relocated start q {left := x} f).trans h
    have hl : start.length = 1+p.length := by simp [start,pre]; omega
    rw [hl] at hh
    exact step (i := .pop false 0 1 (1+p.length)) rfl rfl stop hh

def branch (a b : BitRoutine) : BitRoutine where
  code := choose a.code b.code
  fuel := fun n ↦ a.fuel n+b.fuel n+1
  polynomial := by
    obtain ⟨p,hp⟩ := a.polynomial
    obtain ⟨q,hq⟩ := b.polynomial
    exact ⟨p+q+1,fun n ↦ by simp only [eval_add,eval_one,hp,hq]⟩

theorem selected (a b : BitRoutine) (v : Bool) {xs ys : Bits}
    (h : (if v then b else a).Emits xs ys) :
    (branch a b).Emits (v::xs) ys := by
  obtain ⟨t,ht⟩ := h
  refine ⟨_,run_mono (select_run a.code b.code v xs ys
    ((if v then b else a).fuel xs.length) t (by cases v <;> exact ht)) ?_⟩
  change _ ≤ a.fuel (v::xs).length+b.fuel (v::xs).length+1
  obtain ⟨p,hp⟩ := a.polynomial
  obtain ⟨q,hq⟩ := b.polynomial
  cases v <;> simp only [List.length_cons,Bool.false_eq_true,if_false,if_true,← hp,← hq]
  · exact Nat.add_le_add_right ((evalMono p (Nat.le_succ _)).trans (Nat.le_add_right _ _)) _
  · exact Nat.add_le_add_right ((evalMono q (Nat.le_succ _)).trans (Nat.le_add_left _ _)) _

def tag (b : Bool) (a : BitRoutine) : BitRoutine where
  code := .emit b 1 :: a.code.map (shift 1)
  fuel := fun n ↦ a.fuel n+1
  polynomial := by
    obtain ⟨p,hp⟩ := a.polynomial
    exact ⟨p+1,fun n ↦ by rw [eval_add,hp,eval_one]⟩

theorem tagged (v : Bool) {a : BitRoutine} {xs ys : Bits} (h : a.Emits xs ys) :
    (tag v a).Emits xs (v::ys) := by
  obtain ⟨t,ht⟩ := h
  have hh := (relocated [.emit v 1] a.code {left := xs} (a.fuel xs.length)).trans ht
  have hw := SignBranch.write_prefix [v] hh
  refine ⟨t+1,?_⟩
  have hs : Steps (tag v a).code {left := xs} ⟨1,xs,[],[v]⟩ 1 :=
    step (i := .emit v 1) rfl rfl stop
  exact hs hw

open FieldOps
def body := branch (tag false drop) (tag true (branch (update false).tail (update true).tail))

def tape (xs : Bits) (w : ℕ) (y z : ℤ) := frame xs ++ (frame (word w y) ++ word w z)

theorem ended (w : ℕ) (y z : ℤ) :
    body.Emits (tape [] w y z) (false :: word w z) :=
  selected _ _ false (tagged false (dropped _ _))

theorem advanced (w : ℕ) (y z : ℤ) (b : Bool) (xs : Bits) :
    body.Emits (tape (b::xs) w y z)
      (true :: tape xs w y (2*z + if b then y else 0)) := by
  apply selected _ _ true
  apply tagged true
  apply selected _ _ b
  cases b <;> exact BitRoutine.second xs (updated _ _ _ _)

end FlatnessBits.FieldBranch

namespace FlatnessBits.FieldProduct
open FieldBranch Binary Polynomial
open Iterate (Trace)
attribute [local irreducible] FieldBranch.body

theorem size (xs : Bits) (w : ℕ) (y z : ℤ) :
    (tape xs w y z).length = 2*xs.length+3*w+2 := by
  simp only [tape,List.length_append,SystemFrames.frame_length,word_length]
  omega

def unitCost (w : ℕ) := body.fuel (5*w+2)

theorem unit_mono {x y : Bits} {w : ℕ} (h : body.Emits x y) (hl : x.length ≤ 5*w+2) :
    ∃ f t, run body.code x f = some (y,t) ∧ t ≤ unitCost w := by
  obtain ⟨c,hc,_,hb⟩ := BitRoutine.measured h
  obtain ⟨p,hp⟩ := body.polynomial
  refine ⟨_,c,hc,hb.trans ?_⟩
  rw [unitCost,← hp,← hp]
  exact evalMono p hl

theorem trace (w j : ℕ) (x y : ℤ) (tail : Bits) (hw : j + tail.length ≤ w) :
    ∃ z : ℤ, ∀ (out : Bits) (c : ℕ),
      Trace body.code (tape tail w y (x*y+2^j*z)) out c →
      ∃ t, Trace body.code (tape ((word j x).reverse ++ tail) w y 0) out t ∧
        t ≤ j*unitCost w+c := by
  induction j generalizing x tail with
  | zero =>
    refine ⟨-(x*y),?_⟩
    intro out c h
    simp only [pow_zero,one_mul,add_neg_cancel] at h
    exact ⟨c,h,by omega⟩
  | succ j ih =>
    obtain ⟨z,hz⟩ := ih (x/2) (low x::tail) (by simp only [List.length_cons]; omega)
    let v := x/2*y+2^j*z
    have he : 2*v + (if low x then y else 0) = x*y+2^(j+1)*z := by
      have hh : (if low x then y else 0) = (x%2)*y := by
        by_cases e : x%2=1
        · simp [low,e]
        · simp [low,show x%2=0 by omega]
      rw [hh]
      calc
        _ = (2*(x/2)+x%2)*y+2^(j+1)*z := by unfold v; ring
        _ = _ := by rw [show 2*(x/2)+x%2=x by omega]
    obtain ⟨f,a,ha,ha'⟩ := unit_mono (w := w) (advanced w y v (low x) tail)
      (by rw [size,List.length_cons]; omega)
    rw [he] at ha
    refine ⟨z,?_⟩
    intro out c h
    obtain ⟨t,ht,hb⟩ := hz out (a+c) (.next ha h)
    rw [word,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.succ_mul]
    exact ⟨t,ht,by omega⟩

theorem product_trace (w : ℕ) (x y : ℤ) :
    ∃ t, Trace body.code (tape (word w x).reverse w y 0) (word w (x*y)) t ∧
      t ≤ (w+1)*unitCost w := by
  obtain ⟨z,hz⟩ := trace w w x y [] (by simp)
  obtain ⟨_,a,ha,ha'⟩ := unit_mono (w := w) (ended w y (x*y))
    (by rw [size,List.length_nil]; omega)
  have h : Trace body.code (tape [] w y (x*y+2^w*z)) (word w (x*y)) a := by
    rw [tape,word_add_period]
    exact .last ha
  obtain ⟨t,ht,hb⟩ := hz _ a h
  rw [List.append_nil] at ht
  rw [Nat.succ_mul]
  exact ⟨t,ht,by omega⟩

def total (l : ℕ) := (l+1)*unitCost l

theorem polynomial : ∃ p : Polynomial ℕ, ∀ l, p.eval l = total l := by
  obtain ⟨p,hp⟩ := body.polynomial
  exact ⟨(X+1)*p.comp (5*X+2), fun l ↦ by
    simp only [total,unitCost,eval_mul,eval_add,eval_comp,eval_ofNat,eval_one,eval_X,hp]⟩

def loop := Iterate.routine body.code total polynomial

theorem finished (w : ℕ) (x y : ℤ) :
    loop.Emits (tape (word w x).reverse w y 0) (word w (x*y)) := by
  obtain ⟨t,h,ht⟩ := product_trace w x y
  apply Iterate.emits _ polynomial h
  obtain ⟨p,hp⟩ := polynomial
  apply ht.trans
  change total w ≤ _
  rw [← hp,← hp]
  exact evalMono p (by rw [size,List.length_reverse,word_length]; omega)

def prepare := (BitRoutine.head true BitRoutine.reverse).seq
  (BitRoutine.duplicate.seq FieldOps.zero.tail).tail

theorem prepared (w : ℕ) (x y : ℤ) :
    prepare.Emits (frame (word w x) ++ word w y) (tape (word w x).reverse w y 0) := by
  have h := FieldOps.zeroed (word w y)
  rw [word_length] at h
  have hx := BitRoutine.first true (word w y) (BitRoutine.rev (word w x))
  rw [show FrameMachine.output true (word w x).reverse = frame (word w x).reverse from rfl] at hx
  exact BitRoutine.chain hx (BitRoutine.second _
    (BitRoutine.chain (BitRoutine.dup _) (BitRoutine.second _ h)))

def product := prepare.seq loop

theorem emits (w : ℕ) (x y : ℤ) :
    product.Emits (frame (word w x) ++ word w y) (word w (x*y)) :=
  BitRoutine.chain (prepared w x y) (finished w x y)

theorem certified : ∃ p : Polynomial ℕ, ∀ w : ℕ, ∀ x y : ℤ, ∃ t,
    IndexedCode.compute product (frame (word w x) ++ word w y) = some (word w (x*y),t) ∧
    w < t ∧ t ≤ p.eval w := by
  obtain ⟨p,hp⟩ := product.polynomial
  refine ⟨p.comp (3*X+1),?_⟩
  intro w x y
  obtain ⟨t,he,hl,ht⟩ := BitRoutine.measured (emits w x y)
  rw [word_length] at hl
  refine ⟨t,by rw [IndexedCode.compute,IndexedCode.exact_run]; exact he,hl,?_⟩
  rw [List.length_append,SystemFrames.frame_length,word_length,word_length] at ht
  rw [eval_comp,eval_add,eval_mul,eval_ofNat,eval_one,eval_X,hp,
    show 3*w+1=2*w+1+w by omega]
  exact ht

end FlatnessBits.FieldProduct

namespace FlatnessBits.SignedRow
open OperandBundle OperandPad Binary WordShear Polynomial
attribute [local irreducible] FieldProduct.product FieldOps.sum

/-! One two-stack program for the complete signed update. Only the
three original integer fields are input. All control, copies, changes
of representation and both product loops are inside the program. -/
def read := fork (field TriplePad.block)
  (fork (field minus) (fork (field third) (field second)))

def packed (w : ℕ) (x y a : ℤ) :=
  frame (word w x) ++ (frame (word w (-1)) ++ (frame (word w a) ++ word w y))

theorem read_spec (x y a : ℤ) :
    read.Emits (input x y a) (packed (width x y a) x y a) :=
  paired (copied (OperandRead.first x y a)) (paired
    (copied (OperandRead.constant_read x y a)) (paired (copied (OperandRead.third_read x y a))
      (copied (OperandRead.second_read x y a))))

def signed : BitRoutine :=
  ⟨SignedOutput.code,SignedOutput.fuel,SignedOutput.bound,SignedOutput.bound_eval⟩

theorem signed_spec (w : ℕ) (z : ℤ) (h : EncodingSize.integer z ≤ w) :
    signed.Emits (word w z) (integer z) := by
  change ∃ t, run SignedOutput.code _ (SignedOutput.fuel (word w z).length) = _
  rw [word_length]
  exact SignedOutput.execution _ _ h

def arithmetic := FieldProduct.product.tail.tail.seq
  (FieldProduct.product.tail.seq (FieldOps.sum.seq signed))

theorem arithmetic_spec (x y a : ℤ) :
    arithmetic.Emits (packed (width x y a) x y a) (integer (x + -a*y)) := by
  let w := width x y a
  have h₁ := BitRoutine.second (word w x)
    (BitRoutine.second (word w (-1)) (FieldProduct.emits w a y))
  have h₂ := BitRoutine.second (word w x) (FieldProduct.emits w (-1) (a*y))
  rw [neg_one_mul,← neg_mul] at h₂
  exact BitRoutine.chain h₁ (BitRoutine.chain h₂ (BitRoutine.chain
    (FieldOps.summed w x (-a*y)) (signed_spec w _ (fits x y a))))

def program := read.seq arithmetic

theorem emits (x y a : ℤ) : program.Emits (input x y a) (integer (x-a*y)) := by
  rw [sub_eq_add_neg,← neg_mul]
  exact BitRoutine.chain (read_spec x y a) (arithmetic_spec x y a)

theorem certified : ∃ p : Polynomial ℕ, ∀ x y a : ℤ, ∃ t,
    IndexedCode.compute program (input x y a) = some (integer (x-a*y),t) ∧
    (integer (x-a*y)).length < t ∧ t ≤ p.eval (width x y a) := by
  obtain ⟨p,hp⟩ := program.polynomial
  refine ⟨p.comp (2*X),?_⟩
  intro x y a
  obtain ⟨t,he,hl,ht⟩ := BitRoutine.measured (emits x y a)
  refine ⟨t,by rw [IndexedCode.compute,IndexedCode.exact_run]; exact he,hl,?_⟩
  rw [eval_comp,eval_mul,eval_ofNat,eval_X,hp,← OperandPad.size]
  exact ht

theorem solver : ∃ s : Solver, ∀ x y a : ℤ, s.Produces (input x y a) (integer (x-a*y)) := by
  obtain ⟨p,hp⟩ := program.polynomial
  exact ⟨⟨program.code,p⟩,fun x y a ↦ BitRoutine.to_solver p hp (emits x y a)⟩

end FlatnessBits.SignedRow

namespace FlatnessBits.SignedColumn
open Binary Polynomial
attribute [local irreducible] SignedRow.program

def routine : BitRoutine where
  code := FrameMachine.code true false SignedRow.program.code
  fuel := fun n ↦ n*(2*n+4*SignedRow.program.fuel n+2)+2
  polynomial := by
    obtain ⟨p,hp⟩ := SignedRow.program.polynomial
    exact ⟨X*(2*X+4*p+2)+2,fun n ↦ by simp only [eval_add,eval_mul,eval_X,eval_ofNat,hp]⟩

variable {n : ℕ} (x y : Fin n → ℤ) (a : ℤ)

def get (i : Fin n) := OperandPad.input (x i) (y i) a
def input := (List.ofFn (id : Fin n → Fin n)).flatMap (frame ∘ get x y a)
def result (i : Fin n) := x i - a*y i

theorem size : (input x y a).length =
    4*(EncodingSize.integerVector x + EncodingSize.integerVector y +
      n*EncodingSize.integer a) + n := by
  simp only [input,flat_length,Function.comp_apply,id_eq,get,SystemFrames.frame_length,
    OperandPad.size,WordShear.width,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    EncodingSize.integerVector_eq_sum]
  ring

theorem produces : routine.Emits (input x y a) (vector (result x y a)) := by
  obtain ⟨q,hq⟩ := SignedRow.program.polynomial
  let p : Solver := ⟨SignedRow.program.code,q⟩
  have h (i : Fin n) : p.Produces (get x y a i) (integer (result x y a i)) :=
    BitRoutine.to_solver q hq (SignedRow.emits _ _ _)
  have he := FrameMachine.list_spec false (get x y a) (integer ∘ result x y a)
    (List.ofFn (id : Fin n → Fin n)) h
  have hout : (List.ofFn (id : Fin n → Fin n)).flatMap
      (FrameMachine.output false ∘ (integer ∘ result x y a)) = vector (result x y a) := by
    change (List.ofFn (id : Fin n → Fin n)).flatMap (integer ∘ result x y a) = _
    have hv : List.ofFn (result x y a) =
        (List.ofFn (id : Fin n → Fin n)).map (result x y a) := by rw [List.map_ofFn]; rfl
    rw [vector,hv,List.flatMap_map]
    rfl
  rw [hout] at he
  refine BitRoutine.from_solver (p := FrameMachine.listSolver false p) rfl ?_ he
  intro l
  simp only [FrameMachine.listSolver,p,routine,eval_add,eval_mul,eval_X,eval_ofNat,hq]

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (u v : Fin d → ℤ) (b : ℤ), ∃ t,
    IndexedCode.compute routine (input u v b) = some (vector (result u v b),t) ∧
    (vector (result u v b)).length < t ∧
    t ≤ p.eval (EncodingSize.integerVector u + EncodingSize.integerVector v +
      d*EncodingSize.integer b + d) := by
  obtain ⟨q,hq⟩ := routine.polynomial
  refine ⟨q.comp (4*X),?_⟩
  intro d u v b
  obtain ⟨t,he,hl,ht⟩ := BitRoutine.measured (produces u v b)
  refine ⟨t,by rw [IndexedCode.compute,IndexedCode.exact_run]; exact he,hl,ht.trans ?_⟩
  rw [← hq,eval_comp,eval_mul,eval_ofNat,eval_X,size]
  exact evalMono _ (by omega)

theorem change {d : ℕ} (U : Conforti96.Change d) (j k : Fin d) (a : ℤ) :
    routine.Emits (input (fun i ↦ U i j) (fun i ↦ U i k) a)
      (vector (fun i ↦ (U * Matrix.transvection k j (-a)) i j)) := by
  have eq : (fun i ↦ (U * Matrix.transvection k j (-a)) i j) =
      result (fun i ↦ U i j) (fun i ↦ U i k) a := by
    funext i
    simp [result,sub_eq_add_neg,mul_comm]
  rw [eq]
  exact produces _ _ _

end FlatnessBits.SignedColumn

namespace FlatnessBits.SignedColumn
open RestoreSize Polynomial
variable {n : ℕ} (U : Conforti96.Change n)

theorem column_size (j : Fin n) :
    EncodingSize.integerVector (fun i ↦ U i j) ≤ matrixSize U := by
  rw [EncodingSize.integerVector_eq_sum,matrixSize]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [EncodingSize.integerVector_eq_sum]
  exact Finset.single_le_sum (f := fun k ↦ EncodingSize.integer (U i k))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

theorem real_price : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (V : Conforti96.Change d)
    (j k : Fin d) (a : ℤ), ∃ t,
    IndexedCode.compute routine (input (fun i ↦ V i j) (fun i ↦ V i k) a) =
      some (vector (fun i ↦ (V * Matrix.transvection k j (-a)) i j),t) ∧
    (vector (fun i ↦ (V * Matrix.transvection k j (-a)) i j)).length < t ∧
    t ≤ p.eval (matrixSize V + EncodingSize.integer a) := by
  obtain ⟨q,hq⟩ := routine.polynomial
  refine ⟨q.comp (9*X+4*X*X),?_⟩
  intro d V j k a
  obtain ⟨t,h,hl,hb⟩ := BitRoutine.measured (change V j k a)
  refine ⟨t,by rw [IndexedCode.compute,IndexedCode.exact_run]; exact h,hl,hb.trans ?_⟩
  rw [← hq,eval_comp]
  apply evalMono
  have hj := column_size V j
  have hk := column_size V k
  have hn : d ≤ matrixSize V := by
    apply le_trans _ hj
    rw [EncodingSize.integerVector_eq_sum]
    calc
      _ = ∑ _i : Fin d, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by rw [EncodingSize.integer_eq]; omega
  have hm := Nat.mul_le_mul (hn.trans (Nat.le_add_right _ (EncodingSize.integer a)))
    (Nat.le_add_left (EncodingSize.integer a) (matrixSize V))
  simp only [size,eval_add,eval_X,eval_mul,eval_ofNat,mul_assoc]
  omega

end FlatnessBits.SignedColumn

namespace FlatnessBits.SignedColumn
open FrameMachine
def indexedFrame (p : Program) : Program :=
  let table := p.toArray
  header true ++ List.ofFn fun j : Fin (3*p.length) ↦
    cell false (addr (j.val/3)) (table[j.val/3]?.getD .halt) (j.val%3)
theorem same_code (p : Program) : indexedFrame p = FrameMachine.code true false p := by
  simp only [indexedFrame,FrameMachine.code,List.getElem?_toArray]
def indexedFuel (n : ℕ) := n*(2*n+4*SignedRow.program.fuel n+2)+2
theorem same_fuel (n : ℕ) : indexedFuel n = routine.fuel n := rfl
end FlatnessBits.SignedColumn
