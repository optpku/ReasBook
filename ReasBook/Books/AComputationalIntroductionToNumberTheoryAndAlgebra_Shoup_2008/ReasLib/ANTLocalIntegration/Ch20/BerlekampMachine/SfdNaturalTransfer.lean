/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.NaturalCode
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.SfdTransfer
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine
abbrev srcR := 17
abbrev dstR := 19
abbrev cntR := 21
abbrev strideR := 23
abbrev twoR := 25
abbrev oneR := 27
abbrev zeroR := 29
abbrev tempR := 31

def ports (i : ℕ) : Prop := i=srcR ∨ i=dstR ∨ i=cntR ∨ i=tempR

def nBody : List NatCommand := [.load tempR srcR,.store dstR tempR,.add srcR srcR strideR,
  .add dstR dstR twoR,.sub cntR cntR oneR]

def nCopy (e : ℕ) : Program := [det (.branchNatEq cntR zeroR (e+7) (e+1))] ++
  controlCode nBody ++ [det (.jump e)]

structure Walk {F : Type*} (s : State F) (e src dst n a : ℕ) : Prop where
  pc : s.pc=e
  live : s.status=.running
  src : s.naturals srcR=src
  dst : s.naturals dstR=dst
  count : s.naturals cntR=n
  step : s.naturals strideR=a
  two : s.naturals twoR=2
  one : s.naturals oneR=1
  zero : s.naturals zeroR=0

private theorem n_cycle {F : Type*} [Field F] (P : Program) (e src dst n a : ℕ)
    (s : State F) (loc : Placed P e (nCopy e)) (h : Walk s e src dst (n+1) a)
    (large : 32≤dst) (srcOK : ¬ports src) :
    ∃ z, DetPath P s z 7 ∧ Walk z e (src+a) (dst+2) n a ∧ z.naturals dst=s.naturals src ∧
      (∀ j, ¬ports j → j≠dst → z.naturals j=s.naturals j) ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  let u : State F := {s with pc:=e+1}
  let v := controlState nBody u
  let z : State F := {v with pc:=e}
  obtain ⟨guard,rest⟩ := placed_append (xs:=[det (.branchNatEq cntR zeroR (e+7) (e+1))])
    (ys:=controlCode nBody ++ [det (.jump e)]) (by simpa only [nCopy,List.append_assoc] using loc)
  obtain ⟨inside,last⟩ := placed_append rest
  have pick : P[e]?=some (det (.branchNatEq cntR zeroR (e+7) (e+1))) := by simpa using guard 0 (by simp)
  have back : P[e+6]?=some (det (.jump e)) := by
    change Placed P (e+6) [det (.jump e)] at last
    exact last 0 (by simp)
  have entrance : DetPath P s u 1 := DetPath.one (h.pc.symm ▸ pick)
    (by simp [FieldRAM.step,h.pc,h.live,det_fetch pick,h.count,h.zero,u])
  have middle := control_run P (e+1) nBody u inside rfl h.live
  have vpc : v.pc=e+6 := rfl
  have leave : DetPath P v z 1 := DetPath.one (vpc.symm ▸ back)
    (by simp [FieldRAM.step,show v.status=.running from h.live,vpc,det_fetch back,z])
  have ndst : dst≠tempR := by unfold tempR;omega
  have state : z.naturals=Function.update (Function.update (Function.update (Function.update
    (Function.update s.naturals tempR (s.naturals src)) dst (s.naturals src)) srcR (src+a))
      dstR (dst+2)) cntR n := by
    simp (disch := omega) [z,v,u,nBody,controlState,NatCommand.apply,NatCommand.effect,
      h.src,h.dst,h.count,h.step,h.one,h.two,Function.update_of_ne,ndst,srcR,dstR,cntR,strideR,
      tempR,oneR,twoR,zeroR] at *
  refine ⟨z,entrance.trans (middle.trans leave),?_,?_,?_,rfl,rfl,rfl⟩
  · refine ⟨rfl,h.live,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [state] <;>
      simp (disch := omega) [Function.update_of_ne,h.step,h.one,h.two,h.zero,srcR,dstR,cntR,strideR,
        twoR,oneR,zeroR,tempR] at *
  · rw [state];simp (disch := omega) [Function.update_of_ne,srcR,dstR,cntR,tempR] at *
  · intro j hp hd
    have jne : j≠srcR ∧ j≠dstR ∧ j≠cntR ∧ j≠tempR := by simpa [ports] using hp
    rw [state];simp [Function.update_of_ne,jne.1,jne.2.1,jne.2.2.1,jne.2.2.2,hd]

/-- Copy a natural table on arbitrary source stride to every second destination
register. The original source and every address outside the written slots and
the four dedicated cursors survive, independently of the initial register contents. -/
theorem natural_copy {F : Type*} [Field F] (P : Program) (e src dst n a : ℕ)
    (s : State F) (loc : Placed P e (nCopy e)) (h : Walk s e src dst n a)
    (large : 32≤dst) (source : ∀ j<n, ¬ports (src+a*j))
    (sep : ∀ i<n,∀ j<n,src+a*i≠dst+2*j) :
    ∃ z, DetPath P s z (7*n+1) ∧ Walk z (e+7) (src+a*n) (dst+2*n) 0 a ∧
      (∀ i<n,z.naturals (dst+2*i)=s.naturals (src+a*i)) ∧
      (∀ j, ¬ports j → (∀ i<n,j≠dst+2*i) → z.naturals j=s.naturals j) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  induction n generalizing src dst s with
  | zero =>
    let z : State F := {s with pc:=e+7}
    have pick : P[e]?=some (det (.branchNatEq cntR zeroR (e+7) (e+1))) := by
      exact (loc 0 (by simp [nCopy])).trans (by rfl)
    have path : DetPath P s z 1 := DetPath.one (h.pc.symm ▸ pick)
      (by simp [FieldRAM.step,h.pc,h.live,det_fetch pick,h.count,h.zero,z])
    refine ⟨z,path,?_,by omega,fun _ _ _ => rfl,rfl,rfl,rfl⟩
    simpa only [Nat.mul_zero,Nat.add_zero] using
      (show Walk z (e+7) src dst 0 a from ⟨rfl,h.live,h.src,h.dst,h.count,h.step,h.two,h.one,h.zero⟩)
  | succ n ih =>
    obtain ⟨v,once,pushed,wrote,frame,vf,vo,vs⟩ := n_cycle P e src dst n a s loc h large (by simpa using source 0 (by omega))
    have ix (k : ℕ) : src+a+a*k=src+a*(k+1) := by ring
    have dx (k : ℕ) : dst+2+2*k=dst+2*(k+1) := by omega
    obtain ⟨z,next,halt,values,leave,cf,co,cs⟩ := ih (src+a) (dst+2) v pushed (by omega)
      (fun j hj => ix j ▸ source (j+1) (by omega))
      (fun i hi j hj => by rw [ix,dx]; exact sep (i+1) (by omega) (j+1) (by omega))
    refine ⟨z,?_,by simpa only [ix,dx] using halt,?_,?_,cf.trans vf,co.trans vo,cs.trans vs⟩
    · convert once.trans next using 1 <;> omega
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero]
        rw [leave dst (by simp [ports,srcR,dstR,cntR,tempR];omega) (by omega),wrote]
      | succ j =>
        rw [←dx,values j (by omega),ix]
        exact frame _ (source _ (by omega)) (by simpa using sep (j+1) (by omega) 0 (by omega))
    · intro j hp outside
      exact (leave j hp (fun i hi => dx i ▸ outside (i+1) (by omega))).trans
        (frame j hp (by simpa using outside 0 (by omega)))

end ANTLocal.Ch20.Berlekamp.SfdTransfer
end
