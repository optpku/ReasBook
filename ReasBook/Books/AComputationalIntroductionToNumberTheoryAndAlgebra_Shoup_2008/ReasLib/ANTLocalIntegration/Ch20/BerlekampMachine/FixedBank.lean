/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BankRestart
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine

private theorem lift_charge {F : Type*} [Field F] (P : Program) (c : ℕ) {s z : State F} {n : ℕ}
    (p : DetPath P s z n) : DetPath P (withPriorCharge c s) (withPriorCharge c z) n := by
  induction p with
  | nil => exact .nil _
  | cons get tick rest ih =>
    exact .cons get (by rw [step_prior_charge,tick]) ih

/-- Restart the even bank in a fixed global workspace. When subroutines are
called repeatedly, the protected odd archive does not compound their space bound. -/
theorem restart_fixed {F : Type*} [Field F] (P : Program) (body : FieldRAM.Program)
    (e resume cap : ℕ) (s : State F) (loc : Placed P e (bankCode e resume body))
    (pc : s.pc=e) (live : s.status=.running) (finite : FiniteMemory s) (bounded : s.fieldSpace≤2*cap) :
    ∃ I : FieldRAM.Input F, I.fields.length=cap ∧
      (∀ i,(FieldRAM.initial I).naturals i=s.naturals (evenCell i)) ∧
      (∀ i,(FieldRAM.initial I).fields i=s.fields (evenCell i)) ∧
      ∀ n, (FieldRAM.run body I n).status≠.fault →
        ∃ ticks u, DetPath P s u ticks ∧
          Banked e resume (2*cap) (fun j => s.naturals (oddCell j)) (fun j => s.fields (oddCell j))
            (withPriorCharge s.fieldOps (FieldRAM.run body I n)) u := by
  obtain ⟨N,zero⟩ := finite.naturals
  let I : FieldRAM.Input F := ⟨List.ofFn fun i : Fin N => s.naturals (evenCell i),
    List.ofFn fun i : Fin cap => s.fields (evenCell i)⟩
  have nat i : (FieldRAM.initial I).naturals i=s.naturals (evenCell i) := by
    by_cases h : i<N
    · simp [I,FieldRAM.initial,List.getElem?_ofFn,h]
    · simp [I,FieldRAM.initial,List.getElem?_ofFn,h,zero (evenCell i) (by unfold evenCell;omega)]
  have fields i : (FieldRAM.initial I).fields i=s.fields (evenCell i) := by
    by_cases h : i<cap
    · simp [I,FieldRAM.initial,List.getElem?_ofFn,h]
    · simp [I,FieldRAM.initial,List.getElem?_ofFn,h,finite.fields (evenCell i) (by unfold evenCell;omega)]
  refine ⟨I,by simp [I],nat,fields,?_⟩
  intro n safe
  let clean := {s with fieldOps:=0}
  let kn i := s.naturals (oddCell i)
  let kf i := s.fields (oddCell i)
  have init : Banked e resume (2*cap) kn kf (FieldRAM.initial I) clean := by
    refine ⟨?_,live,fun i => (nat i).symm,fun i => (fields i).symm,fun _ _ => rfl,fun _ => rfl,rfl,bounded.trans (le_max_left _ _)⟩
    simp [FieldRAM.initial,clean,phasePc,pc]
  obtain ⟨t,u,p,bank⟩ := bank_run body P I clean loc init n safe
  have path := lift_charge P s.fieldOps p
  have start : withPriorCharge s.fieldOps clean=s := by simp [withPriorCharge,clean]
  rw [start] at path
  exact ⟨t,_,path,⟨bank.pc,bank.live,bank.nat,bank.field,bank.keptNat,bank.keptField,
    congrArg (·+s.fieldOps) bank.cost,bank.space⟩⟩
end ANTLocal.Ch20.Berlekamp.Handoff
end
