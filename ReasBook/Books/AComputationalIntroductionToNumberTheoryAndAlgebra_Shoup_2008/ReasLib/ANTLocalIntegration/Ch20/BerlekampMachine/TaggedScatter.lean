/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Control
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.TaggedScatter
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.B2Machine

def push : List NatCommand := [.store 0 3,.add 0 0 2,.add 1 1 2,.add 1 1 2]
def scan (e : ℕ) : Program := [det (.natLoad 3 1),det (.branchNatLt 3 2 (e+7) (e+2))] ++
  (controlCode push ++ [det (.jump e)])

def finalize : List NatCommand := [.sub 0 0 2,.sub 0 0 2,.add 1 1 2,.load 3 1,
  .add 1 1 2,.load 2 1,.add 1 1 0,.load 1 1]

structure Cursor {F : Type*} (e T i : ℕ) (values : List ℕ) (s t : State F) : Prop where
  pc : t.pc=e
  live : t.status=.running
  dst : t.naturals 0=i+2
  src : t.naturals 1=T+2*i
  one : t.naturals 2=1
  written : ∀ j, 2 ≤ j → j < i → t.naturals (j+2)=values[j]?.getD 0
  archive : ∀ j, T ≤ j → t.naturals j=s.naturals j
  fields : t.fields=s.fields
  cost : t.fieldOps=s.fieldOps
  space : t.fieldSpace=s.fieldSpace

private theorem read_one {F : Type*} [Field F] (P : Program) (e T i : ℕ) (xs : List ℕ) (s t : State F)
    (placed : Placed P e (scan e)) (cfg : Cursor e T i xs s t) :
    let v := s.naturals (T+2*i)
    ∃ a, DetPath P t a 1 ∧ a.pc=e+1 ∧ a.status=.running ∧
      a.naturals=Function.update t.naturals 3 v ∧ a.fields=t.fields ∧ a.fieldOps=t.fieldOps ∧ a.fieldSpace=t.fieldSpace := by
  let a := FieldRAM.nextNat t 3 (s.naturals (T+2*i))
  have pk : P[e]?=some (det (.natLoad 3 1)) := by simpa [scan] using placed 0 (by change 0 < 7;decide)
  refine ⟨a,DetPath.one (cfg.pc.symm ▸ pk) ?_,?_,cfg.live,rfl,rfl,rfl,rfl⟩
  · simp [FieldRAM.step,cfg.live,cfg.pc,det_fetch pk,cfg.src,cfg.archive (T+2*i) (by omega),a]
  · change t.pc+1=_;rw [cfg.pc]

private theorem walk {F : Type*} [Field F] (P : Program) (e T : ℕ) (xs : List ℕ) (s : State F)
    (placed : Placed P e (scan e)) (big : xs.length+4 ≤ T) (start : 2 ≤ xs.length)
    (table : ∀ i,i < xs.length → s.naturals (T+2*i)=xs[i]?.getD 0)
    (positive : ∀ i,i < xs.length → 0 < (xs[i]?.getD 0)) (endZero : s.naturals (T+2*xs.length)=0)
    (n i : ℕ) (remaining : i+n=xs.length) (lo : 2 ≤ i) (t : State F) (cfg : Cursor e T i xs s t) :
    ∃ k z, DetPath P t z k ∧ Cursor (e+7) T xs.length xs s z := by
  have pk : P[e+1]?=some (det (.branchNatLt 3 2 (e+7) (e+2))) := placed 1 (by change 1 < 7;decide)
  induction n generalizing i t with
  | zero =>
    have eq : i=xs.length := by omega
    subst i
    obtain ⟨a,p,pc,go,nat,fs,op,sp⟩ := read_one P e T xs.length xs s t placed cfg
    have stop := lt_branch_run P a pk pc go
    rw [if_pos (by simp [nat,endZero,cfg.one])] at stop
    refine ⟨_,_,p.trans stop,rfl,go,?_,?_,?_,?_,?_,fs.trans cfg.fields,op.trans cfg.cost,sp.trans cfg.space⟩
    · simpa [nat] using cfg.dst
    · simpa [nat] using cfg.src
    · simpa [nat] using cfg.one
    · intro j j2 top;change a.naturals (j+2)=_;rw [nat,Function.update_of_ne (by omega),cfg.written _ j2 top]
    · intro j hi;change a.naturals j=_;rw [nat,Function.update_of_ne (by omega),cfg.archive _ hi]
  | succ n ih =>
    have hi : i < xs.length := by omega
    let v := xs[i]?.getD 0
    have h := positive i hi
    obtain ⟨a,p,pc,go,nat,fs,op,sp⟩ := read_one P e T i xs s t placed cfg
    rw [table i hi] at nat
    have next := lt_branch_run P a pk pc go
    rw [if_neg (by simp [nat,cfg.one];omega)] at next
    let b := {a with pc:=e+2}
    let c := controlState push b
    have loc := (placed_append (placed_append placed).2).1
    have step : DetPath P b c 4 := control_run P (e+2) push b loc rfl go
    have atC : c.pc=e+6 := by simp [c,b,controlState,push,NatCommand.apply]
    have br : P[e+6]?=some (det (.jump e)) := placed 6 (by change 6 < 7;decide)
    have back := jump_run P c br atC go
    have key : c.naturals=Function.update
       (Function.update (Function.update (Function.update t.naturals 3 v) (i+2) v) 0 (i+3)) 1 (T+2*(i+1)) := by
      simp (disch := omega) [c,b,controlState,push,NatCommand.apply,NatCommand.effect,nat,cfg.dst,cfg.src,cfg.one,
        Function.update_of_ne,v,show T+2*i+1+1=T+2*(i+1) by omega]
    let z := {c with pc:=e}
    have mid : Cursor e T (i+1) xs s z := by
      refine ⟨rfl,go,?_,?_,?_,?_,?_,fs.trans cfg.fields,op.trans cfg.cost,sp.trans cfg.space⟩
      · change c.naturals 0=_;simp [key]
      · change c.naturals 1=_;simp [key]
      · change c.naturals 2=_;simp (disch := omega) [key,Function.update_of_ne,cfg.one]
      · intro j jm jl
        change c.naturals (j+2)=_
        rcases Nat.lt_succ_iff_lt_or_eq.mp jl with lt|rfl
        · simp (disch := omega) [key,Function.update_of_ne,cfg.written _ jm lt]
        · simp (disch := omega) [key,Function.update_of_ne,v]
      · intro j jl
        change c.naturals j=_
        simp (disch := omega) [key,Function.update_of_ne,cfg.archive _ jl]
    obtain ⟨k,fuel,done,ed⟩ := ih (i+1) (by omega) (by omega) z mid
    exact ⟨_,_,p.trans (next.trans (step.trans (back.trans done))),ed⟩

/-- Decode all positive width/exponent words, then restore the first two and
the separate dense-field length before executing the real HALT instruction. -/
theorem scatter_run {F : Type*} [Field F] (P : Program) (e T span : ℕ) (xs : List ℕ) (s : State F)
    (placed : Placed P e (scan e ++ (controlCode finalize ++ [det .halt])))
    (cfg : Cursor e T 2 xs s s) (lo : 2 ≤ xs.length) (big : xs.length+4 ≤ T)
    (table : ∀ i,i < xs.length → s.naturals (T+2*i)=xs[i]?.getD 0)
    (positive : ∀ i,i < xs.length → 0 < (xs[i]?.getD 0)) (sentinel : s.naturals (T+2*xs.length)=0)
    (second : s.naturals (T+2*xs.length+1)=xs[1]?.getD 0)
    (first : s.naturals (T+2*xs.length+2)=xs[0]?.getD 0)
    (tag : s.naturals (T+2*xs.length+2+xs.length)=span) :
    ∃ n z, DetPath P s z n ∧ z.status=.done ∧ (FieldRAM.readOutput z).naturals=xs ∧
      z.naturals 1=span ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=max s.fieldSpace span := by
  obtain ⟨loopLoc,rest⟩ := placed_append placed
  obtain ⟨last,halt⟩ := placed_append rest
  obtain ⟨n,t,path,st⟩ := walk P e T xs s loopLoc big lo table positive sentinel (xs.length-2) 2 (by omega) (by omega) s cfg
  let u := controlState finalize t
  have ending : DetPath P t u 8 := control_run P (e+7) finalize t last st.pc st.live
  have atU : u.pc=e+15 := by simp [u,controlState,finalize,NatCommand.apply,st.pc]
  have regs : u.naturals 0=xs.length ∧ u.naturals 1=span ∧ u.naturals 2=xs[0]?.getD 0 ∧ u.naturals 3=xs[1]?.getD 0 := by
    simp (disch := omega) [u,controlState,finalize,NatCommand.apply,NatCommand.effect,st.src,st.dst,st.one,
      Function.update_of_ne,st.archive _ (show T ≤ T+2*xs.length+1 by omega),st.archive _ (show T ≤ T+2*xs.length+2 by omega),
      st.archive _ (show T ≤ T+2*xs.length+2+xs.length by omega),second,first,tag]
  obtain ⟨r0,r1,r2,r3⟩ := regs
  have outside (i : ℕ) (hi : 4 ≤ i) : u.naturals i=t.naturals i := by
    simp (disch := omega) [u,controlState,finalize,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  have pick : P[u.pc]?=some (det .halt) := by rw [atU];exact halt 0 (by simp)
  let z := {u with status:=FieldRAM.Status.done,fieldSpace:=max u.fieldSpace (u.naturals 1)}
  have done : DetPath P u z 1 := DetPath.one pick (by simp [z,FieldRAM.step,show u.status=.running from st.live,det_fetch pick])
  refine ⟨_,z,path.trans (ending.trans done),rfl,?_,r1,st.fields,st.cost,?space⟩
  case space => change max t.fieldSpace (u.naturals 1)=_;rw [r1,st.space]
  apply List.ext_getElem
  · simpa [FieldRAM.readOutput,z] using r0
  · intro i hi hj
    simp only [FieldRAM.readOutput,List.getElem_ofFn,z]
    have val : u.naturals (i+2)=xs[i]?.getD 0 := by
      match i with
      | 0 => exact r2
      | 1 => exact r3
      | j+2 => exact (outside _ (by omega)).trans (st.written _ (by omega) hj)
    simpa only [List.getElem?_eq_getElem hj,Option.getD_some] using val
end ANTLocal.Ch20.Berlekamp.TaggedScatter
end
