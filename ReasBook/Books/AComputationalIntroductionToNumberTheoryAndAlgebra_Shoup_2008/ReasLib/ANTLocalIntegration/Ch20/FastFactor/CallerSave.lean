/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TrialPorts
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation ANTLocal.Ch20.EDFMachine

def savedCallerRegs := [200,201,202,203,204,205,206,207,208,422,432,433]
def backupRegs : List NatCommand := savedCallerRegs.map (fun i => .copy (900+i) i)
def restoreRegs : List NatCommand := savedCallerRegs.map (fun i => .copy i (900+i))

def CallerBackup {F : Type*} (s z : State F) := ∀ i ∈ savedCallerRegs, z.naturals (900+i)=s.naturals i

theorem CallerBackup.keep {F : Type*} {s z v : State F} (h : CallerBackup s z)
    (frame : ∀ i, 810 ≤ i → v.naturals i=z.naturals i) : CallerBackup s v :=
  fun i hi => (frame _ (by omega)).trans (h i hi)

set_option maxRecDepth 4096 in
theorem caller_save {F : Type*} (s : State F) (zero : s.naturals ctlZero=0) :
    let z := controlState backupRegs s
    CallerBackup s z ∧ (∀ i, i < 1100 ∨ 1333 < i → z.naturals i=s.naturals i) := by
  dsimp only
  constructor
  · intro i hi
    simp only [savedCallerRegs,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [backupRegs,savedCallerRegs,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,zero]
  · intro i hi
    simp only [backupRegs,savedCallerRegs,List.map_cons,List.map_nil,controlState,List.foldl_cons,
      List.foldl_nil,NatCommand.copy,NatCommand.apply,NatCommand.effect,Nat.reduceAdd]
    repeat rw [Function.update_of_ne (by omega)]

set_option maxRecDepth 4096 in
theorem caller_restore {F : Type*} (s z : State F) (zero : z.naturals ctlZero=0) (h : CallerBackup s z) :
    let v := controlState restoreRegs z
    (∀ i∈savedCallerRegs, v.naturals i=s.naturals i) ∧
    (∀ i, i∉savedCallerRegs → v.naturals i=z.naturals i) := by
  dsimp only
  constructor
  · intro i hi
    have v := h i hi
    simp only [savedCallerRegs,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simpa [restoreRegs,savedCallerRegs,controlState,NatCommand.copy,NatCommand.apply,NatCommand.effect,zero] using v
  · intro i hi
    simp only [savedCallerRegs,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    simp only [restoreRegs,savedCallerRegs,List.map_cons,List.map_nil,controlState,List.foldl_cons,
      List.foldl_nil,NatCommand.copy,NatCommand.apply,NatCommand.effect]
    repeat rw [Function.update_of_ne (by tauto)]

end ANTLocal.Ch20.FastFactor
end
