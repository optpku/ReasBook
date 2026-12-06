/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Control
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.PaddedTransfer
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.B2Machine
open FieldRAM (nextField)
abbrev src := 101
abbrev dst := 103
abbrev ndata := 105
abbrev width := 107
abbrev srcStep := 109
abbrev dstStep := 111
abbrev zero := 113
abbrev one := 115

def code (e : ℕ) : Program := deterministic
  [.branchNatEq width zero (e+10) (e+1),.branchNatEq ndata zero (e+5) (e+2),.fieldMove dst src,
   .natSub ndata ndata one,.jump (e+6),.fieldConst dst 0,.natAdd src src srcStep,
   .natAdd dst dst dstStep,.natSub width width one,.jump e]

structure At {F : Type*} (e a b m n sa sb : ℕ) (t : State F) : Prop where
  pc : t.pc=e
  live : t.status=.running
  read : t.naturals src=a
  write : t.naturals dst=b
  data : t.naturals ndata=m
  count : t.naturals width=n
  si : t.naturals srcStep=sa
  di : t.naturals dstStep=sb
  z : t.naturals zero=0
  o : t.naturals one=1

def Frame {F : Type*} (s z : State F) := ∀ i, i≠src → i≠dst → i≠ndata → i≠width → z.naturals i=s.naturals i

private theorem cycle {F : Type*} [Field F] (P : Program) (e a b m n sa sb : ℕ) (s : State F)
    (loc : Placed P e (code e)) (h : At e a b m (n+1) sa sb s) :
    ∃ k t, DetPath P s t k ∧ At e (a+sa) (b+sb) (m-1) n sa sb t ∧
      t.fields=Function.update s.fields b (if 0<m then s.fields a else 0) ∧ Frame s t ∧
      t.fieldOps=s.fieldOps ∧ t.fieldSpace≤max s.fieldSpace (max (a+1) (b+1)) := by
  let s1 := {s with pc:=e+1}
  have f0 : P[e]?=some (det (.branchNatEq width zero (e+10) (e+1))) := by simpa using placed_det (i:=0) loc rfl
  have enter := eq_branch_run P s f0 h.pc h.live
  rw [if_neg (by rw [h.count,h.z];omega)] at enter
  have f1 : P[e+1]?=some (det (.branchNatEq ndata zero (e+5) (e+2))) := placed_det (i:=1) loc rfl
  have select := eq_branch_run P s1 f1 rfl h.live
  have a1 : s1.naturals ndata=m := h.data
  have z1 : s1.naturals zero=0 := h.z
  obtain ⟨k,t,chosen,pt,live,fs,ns,ops,room⟩ :
      ∃ k t, DetPath P s1 t k ∧ t.pc=e+6 ∧ t.status=.running ∧
        t.fields=Function.update s.fields b (if 0<m then s.fields a else 0) ∧
        t.naturals=Function.update s.naturals ndata (m-1) ∧ t.fieldOps=s.fieldOps ∧
        t.fieldSpace≤max s.fieldSpace (max (a+1) (b+1)) := by
    cases m with
    | zero =>
      rw [if_pos (a1.trans z1.symm)] at select
      let s2 := {s1 with pc:=e+5}
      let s3 := nextField s2 b (0:F) [] 0
      have f5 : P[e+5]?=some (det (.fieldConst dst 0)) := placed_det (i:=5) loc rfl
      have run : DetPath P s2 s3 1 := DetPath.one f5 (by simp [s2,s1,s3,FieldRAM.step,h.live,h.write,det_fetch f5])
      refine ⟨_,s3,select.trans run,rfl,h.live,by rfl,?_,rfl,?_⟩
      · change s.naturals=Function.update s.naturals ndata 0
        rw [←h.data,Function.update_eq_self]
      · change max s.fieldSpace (b+1) ≤ _;omega
    | succ m =>
      rw [if_neg (by rw [a1,z1];omega)] at select
      let s2 := {s1 with pc:=e+2}
      let s3 := nextField s2 b (s.fields a) [a] 0
      let s4 := FieldRAM.nextNat s3 ndata m
      have f2 : P[e+2]?=some (det (.fieldMove dst src)) := placed_det (i:=2) loc rfl
      have f3 : P[e+3]?=some (det (.natSub ndata ndata one)) := placed_det (i:=3) loc rfl
      have f4 : P[e+4]?=some (det (.jump (e+6))) := placed_det (i:=4) loc rfl
      have p2 : DetPath P s2 s3 1 := DetPath.one f2 (by simp [FieldRAM.step,s2,s1,s3,h.live,h.read,h.write,det_fetch f2])
      have p3 : DetPath P s3 s4 1 := DetPath.one f3 (by simp [FieldRAM.step,s3,s2,s1,s4,nextField,FieldRAM.touch,h.live,h.data,h.o,det_fetch f3])
      have p4 := jump_run P s4 f4 rfl h.live
      refine ⟨_,_,select.trans (p2.trans (p3.trans p4)),rfl,h.live,?_,rfl,rfl,?_⟩
      · simp only [Nat.zero_lt_succ,if_true];rfl
      · change max (max s.fieldSpace (b+1)) (a+1) ≤ _;omega
  let cs : List NatCommand := [.add src src srcStep,.add dst dst dstStep,.sub width width one]
  have cp : Placed P (e+6) (controlCode cs) := by
    intro i low
    have max : i<3 := low
    interval_cases i <;> first | exact loc 6 (by change 6<10;decide) | exact loc 7 (by change 7<10;decide) | exact loc 8 (by change 8<10;decide)
  let u := controlState cs t
  have adv : DetPath P t u 3 := control_run P _ _ _ cp pt live
  have ed : u.pc=e+9 := by simp [u,cs,controlState,NatCommand.apply,pt]
  have f9 : P[e+9]?=some (det (.jump e)) := placed_det (i:=9) loc rfl
  have back := jump_run P u f9 ed live
  refine ⟨_,_,enter.trans (chosen.trans (adv.trans back)),?_,fs,?_,ops,room⟩
  · refine ⟨rfl,live,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [u,cs,controlState,NatCommand.apply,NatCommand.effect,ns,h.read,h.write,h.data,h.count,h.si,h.di,h.z,h.o,
        src,dst,ndata,width,srcStep,dstStep,zero,one]
  · intro i h1 h2 h3 h4
    change u.naturals i=s.naturals i
    simp [u,cs,controlState,NatCommand.apply,NatCommand.effect,ns,Function.update_of_ne,h1,h2,h3,h4]

/-- Forward transfer of a possibly padded strided row. The one-sided overlap
condition permits scatter/gather at different strides as well as in-place
compaction. No field arithmetic or equality test is performed. -/
theorem run {F : Type*} [Field F] (P : Program) (e a b m n sa sb : ℕ) (s : State F)
    (loc : Placed P e (code e)) (h : At e a b m n sa sb s) (inc : 0<sb)
    (safe : ∀ i j, i<j → j<n → b+sb*i ≠ a+sa*j) :
    ∃ k z, DetPath P s z k ∧ At (e+10) (a+sa*n) (b+sb*n) (m-n) 0 sa sb z ∧ Frame s z ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace≤max s.fieldSpace (max (a+sa*n+1) (b+sb*n+1)) ∧
      (∀ i<n, z.fields (b+sb*i)=if i<m then s.fields (a+sa*i) else 0) ∧
      ∀ i, (∀ j<n, i≠b+sb*j) → z.fields i=s.fields i := by
  induction n generalizing a b m s with
  | zero =>
    have f0 : P[e]?=some (det (.branchNatEq width zero (e+10) (e+1))) := by simpa using placed_det (i:=0) loc rfl
    have done := eq_branch_run P s f0 h.pc h.live
    rw [if_pos (h.count.trans h.z.symm)] at done
    refine ⟨_,_,done,?_,fun _ _ _ _ _ => rfl,rfl,le_max_left _ _,by omega,fun _ _ => rfl⟩
    simpa only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero] using
      (show At (e+10) a b m 0 sa sb {s with pc:=e+10} from ⟨rfl,h.live,h.read,h.write,h.data,h.count,h.si,h.di,h.z,h.o⟩)
  | succ n ih =>
    obtain ⟨q,t,step,mid,fs,fr,op,sp⟩ := cycle P e a b m n sa sb s loc h
    have nextSafe : ∀ i j, i<j → j<n → b+sb+sb*i ≠ a+sa+sa*j := by
      intro i j lt hi
      simpa only [Nat.mul_succ,add_assoc,add_comm,add_left_comm] using safe (i+1) (j+1) (by omega) (by omega)
    obtain ⟨k,z,rest,finish,frame,cost,space,data,out⟩ := ih _ _ _ _ mid nextSafe
    have ba (i : ℕ) : b+sb+sb*i=b+sb*(i+1) := by rw [Nat.mul_succ];omega
    have aa (i : ℕ) : a+sa+sa*i=a+sa*(i+1) := by rw [Nat.mul_succ];omega
    rw [aa,ba] at finish space
    have ib : b ≤ b+sb*(n+1) := Nat.le_add_right _ _
    have ia : a ≤ a+sa*(n+1) := Nat.le_add_right _ _
    refine ⟨_,_,step.trans rest,?_,fun i l r m n => (frame i l r m n).trans (fr i l r m n),
      cost.trans op,?_,?_,?_⟩
    · simpa only [Nat.sub_sub, Nat.add_comm 1 n] using finish
    · omega
    · intro i hi
      cases i with
      | zero =>
        have none (j : ℕ) (hj : j<n) : b≠b+sb+sb*j := by omega
        simp only [Nat.mul_zero,Nat.add_zero,out _ none,fs,Function.update_self]
      | succ i =>
        have hit := data i (by omega)
        rw [ba,aa] at hit
        have sep := (safe 0 (i+1) (by omega) hi).symm
        simp only [Nat.mul_zero,Nat.add_zero] at sep
        simpa only [fs,Function.update_of_ne sep,show (i<m-1)=(i+1<m) from propext (by omega)] using hit
    · intro i untouched
      have lo : i≠b := by simpa only [Nat.mul_zero,Nat.add_zero] using untouched 0 (by omega)
      rw [out i (fun j hj => by rw [ba];exact untouched _ (by omega)),fs,Function.update_of_ne lo]
end ANTLocal.Ch20.Berlekamp.PaddedTransfer
end
