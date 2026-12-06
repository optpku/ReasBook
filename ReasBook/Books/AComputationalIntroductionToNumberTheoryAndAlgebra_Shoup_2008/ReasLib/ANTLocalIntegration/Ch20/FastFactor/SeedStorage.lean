/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TrialPorts
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.ZeroBank
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine

def erasePorts (a n : ℕ) : List NatCommand := [.copy zeroPtr a,.copy zeroLen n]
def eraseCode (e a n : ℕ) : Program := controlCode (erasePorts a n) ++ zeroCode (e+2)

theorem erase_run {F : Type*} [Field F] (P : Program) (e ar nr a n : ℕ) (s : State F)
    (loc : Placed P e (eraseCode e ar nr)) (pc : s.pc=e) (live : s.status=.running)
    (addr : s.naturals ar=a) (len : s.naturals nr=n) (safe : nr≠zeroPtr)
    (zero : s.naturals ctlZero=0) (one : s.naturals ctlOne=1) :
    ∃ ticks z, DetPath P s z ticks ∧ z.pc=e+7 ∧ z.status=.running ∧
      (∀ i, i≠zeroPtr → i≠zeroLen → z.naturals i=s.naturals i) ∧
      (∀ i, a ≤ i → i < a+n → z.fields i=0) ∧ (∀ i, i < a ∨ a+n ≤ i → z.fields i=s.fields i) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (a+n) := by
  obtain ⟨setup,code⟩ := placed_append loc
  let u := controlState (erasePorts ar nr) s
  have start : DetPath P s u 2 := control_run P e _ s setup pc live
  have pre : ZeroAt u (e+2) a n := by
    constructor <;> simp [u,erasePorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
      pc,live,addr,len,zero,one,Function.update_of_ne,safe,Nat.add_assoc]
  obtain ⟨z,run,ready,regs,fee,space,cleared,far⟩ := zero_run P (e+2) a n u code pre
  refine ⟨_,z,start.trans run,ready.pc.trans (by omega),ready.live,?_,?_,far,fee,space⟩
  · intro i x y
    rw [regs i x y]
    simp [u,erasePorts,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,
      Function.update_of_ne,x,y]
  · intro i lo hi
    simpa only [show a+(i-a)=i by omega] using cleared (i-a) (by omega)

def unitWrites (rs : List ℕ) : Program := rs.map (fun i => det (.fieldConst i 1))

theorem unit_writes_run {F : Type*} [Field F] (P : Program) (e cap : ℕ) (rs : List ℕ) (s : State F)
    (loc : Placed P e (unitWrites rs)) (pc : s.pc=e) (live : s.status=.running)
    (room : ∀ r∈rs, s.naturals r < cap) :
    ∃ z, DetPath P s z rs.length ∧ z.pc=e+rs.length ∧ z.status=.running ∧
      z.naturals=s.naturals ∧
      (∀ i, z.fields i=if i∈rs.map s.naturals then 1 else s.fields i) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace cap := by
  induction rs generalizing e s with
  | nil => exact ⟨s,.nil s,pc,live,rfl,fun i => by simp,rfl,le_max_left ..⟩
  | cons reg rs ih =>
    have site : Placed P e ([det (.fieldConst reg 1)]++unitWrites rs) := loc
    obtain ⟨head,tail⟩ := placed_append site
    have op : P[e]?=some (det (.fieldConst reg 1)) := head 0 (by simp)
    let v := FieldRAM.nextField s (s.naturals reg) (1:F) [] 0
    have one : DetPath P s v 1 := by
      apply DetPath.one (by simpa only [pc] using op)
      simp [FieldRAM.step,pc,live,det_fetch op,v]
    obtain ⟨z,next,here,go,regs,out,fee,space⟩ := ih (e+1) v tail
      (by change s.pc+1=_; omega) live (fun j hj => room j (.tail reg hj))
    refine ⟨z,by simpa only [List.length_cons,Nat.add_comm 1] using one.trans next,
      here.trans (by simp only [List.length_cons]; omega),go,regs,?_,fee,?_⟩
    · intro i; rw [out i]
      change (if i∈rs.map s.naturals then 1 else Function.update s.fields (s.naturals reg) 1 i)=_
      by_cases a : i=s.naturals reg
      · subst i; simp
      · simp [a,Function.update_of_ne a]
    · have lim := room reg (by simp)
      exact space.trans (by change max (max s.fieldSpace (s.naturals reg+1)) cap ≤ _; omega)

end ANTLocal.Ch20.FastFactor
end
