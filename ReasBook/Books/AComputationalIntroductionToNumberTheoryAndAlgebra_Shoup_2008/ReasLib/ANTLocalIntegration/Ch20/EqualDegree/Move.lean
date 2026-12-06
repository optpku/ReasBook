/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Det
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation
open FieldRAM (nextNat nextField touch)

abbrev moveSrc := 240
abbrev moveDst := 241
abbrev moveCount := 242
abbrev ctlZero := 245
abbrev ctlOne := 246

def moveCode (entry : ℕ) : List Instr :=
  [.branchNatEq moveCount ctlZero (entry+6) (entry+1),
   .fieldMove moveDst moveSrc, .natAdd moveSrc moveSrc ctlOne,
   .natAdd moveDst moveDst ctlOne, .natSub moveCount moveCount ctlOne, .jump entry]

def moveFrame {F : Type*} (m z : State F) : Prop :=
  ∀ i, i ≠ moveSrc → i ≠ moveDst → i ≠ moveCount → z.naturals i=m.naturals i

theorem moveFrame.trans {F : Type*} {m n z : State F}
    (a : moveFrame m n) (b : moveFrame n z) : moveFrame m z :=
  fun i h j k => (b i h j k).trans (a i h j k)

structure MoveAt {F : Type*} (s : State F) (entry src dst n : ℕ) : Prop where
  pc : s.pc=entry
  running : s.status=.running
  src : s.naturals moveSrc=src
  dst : s.naturals moveDst=dst
  n : s.naturals moveCount=n
  zero : s.naturals ctlZero=0
  one : s.naturals ctlOne=1

private theorem path_at {F : Type*} [Field F] {P : Program} {s z : State F} {pc : ℕ} {op : Instr}
    (placed : P[pc]?=some (det op)) (h : s.pc=pc)
    (tick : FieldRAM.step (RandomFieldRAM.deterministicCode P) s=z) : DetPath P s z 1 :=
  DetPath.one (h.symm ▸ placed) tick

private theorem move_cycle {F : Type*} [Field F] (P : Program) (entry src dst n : ℕ)
    (m : State F) (loc : Placed P entry (deterministic (moveCode entry)))
    (live : MoveAt m entry src dst (n+1)) :
    ∃ u, DetPath P m u 6 ∧ MoveAt u entry (src+1) (dst+1) n ∧ moveFrame m u ∧
      u.fields=Function.update m.fields dst (m.fields src) ∧
      u.fieldOps=m.fieldOps ∧ u.fieldSpace=max (max m.fieldSpace (dst+1)) (src+1) := by
  let s1 : State F := {m with pc:=entry+1}
  let s2 := nextField s1 dst (m.fields src) [src] 0
  let s3 := nextNat s2 moveSrc (src+1)
  let s4 := nextNat s3 moveDst (dst+1)
  let s5 := nextNat s4 moveCount n
  let out : State F := {s5 with pc:=entry}
  have f0 : P[entry]?=some (det (.branchNatEq moveCount ctlZero (entry+6) (entry+1))) := by
    simpa only [Nat.add_zero] using placed_det (i:=0) loc rfl
  have f1 : P[entry+1]?=some (det (.fieldMove moveDst moveSrc)) := placed_det (i:=1) loc rfl
  have f2 : P[entry+2]?=some (det (.natAdd moveSrc moveSrc ctlOne)) := placed_det (i:=2) loc rfl
  have f3 : P[entry+3]?=some (det (.natAdd moveDst moveDst ctlOne)) := placed_det (i:=3) loc rfl
  have f4 : P[entry+4]?=some (det (.natSub moveCount moveCount ctlOne)) := placed_det (i:=4) loc rfl
  have f5 : P[entry+5]?=some (det (.jump entry)) := placed_det (i:=5) loc rfl
  have t0 : DetPath P m s1 1 :=
    path_at f0 live.pc (by simp [FieldRAM.step,live.running,live.pc,det_fetch f0,live.n,live.zero,s1])
  have t1 : DetPath P s1 s2 1 :=
    path_at f1 rfl (by simp [FieldRAM.step,s2,s1,live.running,det_fetch f1,live.src,live.dst])
  have t2 : DetPath P s2 s3 1 :=
    path_at f2 rfl (by simp [FieldRAM.step,s2,s1,nextField,touch,live.running,det_fetch f2,live.src,live.one,s3])
  have t3 : DetPath P s3 s4 1 :=
    path_at f3 rfl (by simp [FieldRAM.step,s3,s2,s1,nextField,touch,nextNat,live.running,det_fetch f3,live.dst,live.one,s4])
  have t4 : DetPath P s4 s5 1 :=
    path_at f4 rfl (by simp [FieldRAM.step,s4,s3,s2,s1,nextField,touch,nextNat,live.running,det_fetch f4,live.n,live.one,s5])
  have t5 : DetPath P s5 out 1 :=
    path_at f5 rfl (by simp [FieldRAM.step,s5,s4,s3,s2,s1,nextField,touch,nextNat,live.running,det_fetch f5,out])
  refine ⟨out,t0.trans (t1.trans (t2.trans (t3.trans (t4.trans t5)))),?_,?_,rfl,?_,rfl⟩
  · refine ⟨rfl,live.running,?_,?_,?_,?_,?_⟩ <;>
      simp [out,s5,s4,s3,s2,s1,nextField,touch,nextNat,live.zero,live.one]
  · intro i x y z
    simp [out,s5,s4,s3,s2,s1,nextField,touch,nextNat,Function.update_of_ne,x,y,z]
  · simp [out,s5,s4,s3,s2,s1,nextField,touch,nextNat]

theorem move_run {F : Type*} [Field F] (P : Program) (entry src dst n : ℕ)
    (m : State F) (loc : Placed P entry (deterministic (moveCode entry)))
    (live : MoveAt m entry src dst n) (apart : src+n ≤ dst ∨ dst+n ≤ src) :
    ∃ out, DetPath P m out (6*n+1) ∧ MoveAt out (entry+6) (src+n) (dst+n) 0 ∧
      moveFrame m out ∧ out.fieldOps=m.fieldOps ∧
      out.fieldSpace ≤ max m.fieldSpace (max (src+n) (dst+n)) ∧
      (∀ i < n, out.fields (dst+i)=m.fields (src+i)) ∧
      (∀ i, (i < dst ∨ dst+n ≤ i) → out.fields i=m.fields i) := by
  induction n generalizing src dst m with
  | zero =>
    let out : State F := {m with pc:=entry+6}
    have fetch : P[entry]?=some (det (.branchNatEq moveCount ctlZero (entry+6) (entry+1))) := by
      simpa only [Nat.add_zero] using placed_det (i:=0) loc rfl
    have path : DetPath P m out 1 := path_at fetch live.pc
      (by simp [FieldRAM.step,live.running,live.pc,det_fetch fetch,live.n,live.zero,out])
    exact ⟨out,path,⟨rfl,live.running,live.src,live.dst,live.n,live.zero,live.one⟩,
      fun _ _ _ _ => rfl,rfl,le_max_left _ _,by omega,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,step,ready,keep,fields,ops,space⟩ := move_cycle P entry src dst n m loc live
    have sep : src+1+n ≤ dst+1 ∨ dst+1+n ≤ src+1 := by omega
    obtain ⟨out,rest,endAt,keepOut,opsOut,spaceOut,data,frame⟩ := ih (src+1) (dst+1) u ready sep
    have csrc : src+1+n=src+(n+1) := by omega
    have cdst : dst+1+n=dst+(n+1) := by omega
    have ticks : 6+(6*n+1)=6*(n+1)+1 := by omega
    refine ⟨out,by rw [←ticks]; exact step.trans rest,by simpa only [csrc,cdst] using endAt,
      keep.trans keepOut,opsOut.trans ops,?_,?_,?_⟩
    · rw [space,csrc,cdst] at spaceOut
      apply spaceOut.trans
      exact max_le (max_le (max_le (le_max_left _ _) (by
        have h := (le_max_right m.fieldSpace (max (src+(n+1)) (dst+(n+1))))
        exact (show dst+1 ≤ dst+(n+1) by omega).trans ((le_max_right _ _).trans h)))
        (by have h := (le_max_right m.fieldSpace (max (src+(n+1)) (dst+(n+1))))
            exact (show src+1 ≤ src+(n+1) by omega).trans ((le_max_left _ _).trans h))) (le_max_right _ _)
    · intro i hi
      cases i with
      | zero =>
        simpa [fields] using frame dst (.inl (by omega))
      | succ i =>
        have s : src+1+i=src+(i+1) := by omega
        have d : dst+1+i=dst+(i+1) := by omega
        rw [←d,data i (by omega),s,fields,Function.update_of_ne (by omega : src+(i+1) ≠ dst)]
    · intro i hi
      rw [frame i (by omega),fields,Function.update_of_ne (by omega : i ≠ dst)]

end ANTLocal.Ch20.EDFMachine
end
