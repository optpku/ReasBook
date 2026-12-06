/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SqrtPath
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.AgendaFrame
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.BankTransfer
import Mathlib.Tactic

/-! After the compact factors have been copied to odd cells, release the
even DDF workspace before entering an independent random EDF computation. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation EDFMachine Berlekamp.B2Machine CantorZassenhaus CantorZassenhaus.Agenda

def clearDegree : List NatCommand := [.constant 61 1,.sub 60 wWord 61]
def clearPorts (K : ℕ) : List NatCommand :=
  [.constant Transfer.source 1,.constant Transfer.target 0,.constant Transfer.count 0,
   .constant Transfer.width K,.mul Transfer.width Transfer.width 60,.mul Transfer.width Transfer.width 85,
   .add Transfer.width Transfer.width wWord]
def clearDdfCode (e K : ℕ) : Program := controlCode clearDegree ++
  (deterministic (sqrtControlCode (e+2)) ++ (controlCode (clearPorts K) ++ Transfer.fSegment (e+16)))

theorem clear_ddf_run {F : Type*} [Field F] (P : Program) (e K d : ℕ) (s : State F)
    (loc : Placed P e (clearDdfCode e K)) (pc : s.pc=e) (live : s.status=.running)
    (inputWidth : s.naturals wWord=d+1) (unused : ∀ i, d+1+K*d*(d.sqrt+1) ≤ i → s.fields (2*i)=0) :
    ∃ n z, DetPath P s z n ∧ z.pc=e+34 ∧ z.status=.running ∧ (∀ i,z.fields (2*i)=0) ∧
      (∀ i,Durable i → z.naturals i=s.naturals i) ∧ (∀ i,z.fields (2*i+1)=s.fields (2*i+1)) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (2*(d+1+K*d*(d.sqrt+1))+2) := by
  let N := d+1+K*d*(d.sqrt+1)
  obtain ⟨first,rest⟩ := placed_append loc
  obtain ⟨sq,rest⟩ := placed_append rest
  obtain ⟨pr,copy⟩ := placed_append rest
  let a := controlState clearDegree s
  have p : DetPath P s a 2 := control_run P e clearDegree s first pc live
  have pcA : a.pc=e+2 := (controlledState_frame clearDegree s).1.trans (by rw [pc];rfl)
  have dA : a.naturals 60=d := by simp [a,clearDegree,controlState,NatCommand.apply,NatCommand.effect,inputWidth]
  obtain ⟨n,b,path,pcB,goB,h,fb,ob,sb,nb⟩ := sqrt_control_path P a (e+2) d sq pcA live dA
  have db := (nb 60 (by decide) (by decide) (by decide) (by decide)).trans dA
  have wA : a.naturals wWord=d+1 := by
    calc a.naturals wWord=s.naturals wWord := by simp [a,clearDegree,controlState,NatCommand.apply,NatCommand.effect,wWord]
         _ = _ := inputWidth
  have wb := (nb wWord (by decide) (by decide) (by decide) (by decide)).trans wA
  let c := controlState (clearPorts K) b
  have q : DetPath P b c 7 := control_run P ((e+2)+7) (clearPorts K) b pr pcB goB
  have pcC : c.pc=e+16 := (controlledState_frame (clearPorts K) b).1.trans (by rw [pcB];change e+2+7+7=e+16;omega)
  have num : c.naturals Transfer.width=N := by
    simp [c,clearPorts,controlState,NatCommand.apply,NatCommand.effect,db,h,wb,N,Nat.add_comm]
  have len : Placed P (e+16) (Transfer.fSegment (e+16)) := by
    change Placed P (e+2+7+7) _ at copy
    simpa only [Nat.add_assoc,Nat.reduceAdd] using copy
  obtain ⟨k,z,run,last,end_,zeros,old,ns,fee,room⟩ := Transfer.coefficients P (e+16) c 1 0 0 N len pcC goB
    (by rfl) (by rfl) (by rfl) num (by intros;omega)
  have field : c.fields=s.fields := fb
  have ops : c.fieldOps=s.fieldOps := ob
  have mem : c.fieldSpace=s.fieldSpace := sb
  refine ⟨_,z,((p.trans path).trans q).trans run,last.trans (by omega),end_,?_,?_,?_,fee.trans ops,?_⟩
  · intro i
    by_cases lt : i<N
    · simpa using zeros i lt
    · exact (old _ (by intros;omega)).trans ((congrFun field _).trans (unused i (by omega)))
  · intro i keep
    have hi : 149 < i := by unfold Durable at keep;omega
    rw [ns _ (.inr (by omega))]
    have cN : c.naturals i=b.naturals i := by
      simp (disch:=omega) [c,clearPorts,controlState,NatCommand.apply,NatCommand.effect,
        Transfer.source,Transfer.target,Transfer.count,Transfer.width,Function.update_of_ne]
    rw [cN,nb _ (by omega) (by omega) (by omega) (by omega)]
    simp (disch:=omega) [a,clearDegree,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne]
  · intro i; exact (old _ (by intros;omega)).trans (congrFun field _)
  · rw [mem] at room;exact room.trans (max_le_max_left _ (by omega))

end ANTLocal.Ch20.FastFactor
