/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableAppend
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableSweep
import Mathlib.Tactic

/-! Control transfers of the table DDF loop. The guard tests the actual
current residual degree. The back edge uses the selected divisor degree. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation.FieldRAM EDFMachine DdfMachine

def tableGuardStart : List NatCommand := [.add 79 65 63,.add 80 79 79]
def tableGuardCode (e finish : ℕ) : ANTLocal.Computation.FieldRAM.Program :=
  (tableGuardStart.map NatCommand.emit) ++ [.branchNatLt 61 80 finish (e+3)]
def tablePrepare : List NatCommand := [.add 68 82 62,.add 69 83 62,.add 67 66 72,
  .add 78 64 62,.add 0 72 62,.add 1 61 63]
def tableReenter : List NatCommand := [.constant 62 0,.constant 63 1,.sub 61 61 8,.add 65 65 63]
def tableReenterCode (loop : ℕ) : ANTLocal.Computation.FieldRAM.Program :=
  (tableReenter.map NatCommand.emit) ++ [.jump loop]

attribute [local irreducible] run

theorem table_guard_run {F : Type*} [Ring F] (P : ANTLocal.Computation.FieldRAM.Program) (x : Input F)
    (t e finish d k : ℕ) (site : ∀ i < 3, P[e+i]?=(tableGuardCode e finish)[i]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (deg : (run P x t).naturals 61=d) (idx : (run P x t).naturals 65=k)
    (one : (run P x t).naturals 63=1) :
    let s := run P x t
    let z := run P x (t+3)
    z.pc=(if 2*(k+1) ≤ d then e+3 else finish) ∧ z.status=.running ∧
    z.naturals 79=k+1 ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
    ∀ j, j ≠ 79 → j ≠ 80 → z.naturals j=s.naturals j := by
  obtain ⟨pre,post⟩ := @table_placed_parts _ P _ _ e (show ∀ j < (tableGuardCode e finish).length,_ from site)
  have go := table_controls_run P x tableGuardStart t e pre pc live
  change run P x (t+2)=_ at go
  have f : P[e+2]?=some (.branchNatLt 61 80 finish (e+3)) := post 0 (by simp)
  have g : run P x (t+3)={run P x (t+2) with pc:=if 2*(k+1) ≤ d then e+3 else finish} := by
    rw [run,go]; simp [step,controlState,tableGuardStart,NatCommand.apply,NatCommand.effect,live,pc,f,one,idx,deg]
    by_cases h : 2*(k+1) ≤ d <;> simp [h,show d < (k+1)+(k+1) ↔ ¬ 2*(k+1) ≤ d by omega]
  dsimp only;rw [g,go]
  refine ⟨rfl,live,?_,rfl,rfl,rfl,?_⟩
  · simp [controlState,tableGuardStart,NatCommand.apply,NatCommand.effect,idx,one]
  · intro j h79 h80;simp [controlState,tableGuardStart,NatCommand.apply,NatCommand.effect,Function.update_of_ne,h79,h80]

theorem table_reenter_run {F : Type*} [Ring F] (P : ANTLocal.Computation.FieldRAM.Program) (x : Input F)
    (t e loop d k h : ℕ) (site : ∀ i < 5, P[e+i]?=(tableReenterCode loop)[i]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (deg : (run P x t).naturals 61=d) (idx : (run P x t).naturals 65=k)
    (factor : (run P x t).naturals 8=h) :
    let s := run P x t
    let z := run P x (t+5)
    z.pc=loop ∧ z.status=.running ∧ z.naturals 61=d-h ∧ z.naturals 65=k+1 ∧
    z.naturals 62=0 ∧ z.naturals 63=1 ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
    ∀ j, j ≠ 61 → j ≠ 62 → j ≠ 63 → j ≠ 65 → z.naturals j=s.naturals j := by
  obtain ⟨pre,post⟩ := @table_placed_parts _ P _ _ e (show ∀ j < (tableReenterCode loop).length,_ from site)
  have go := table_controls_run P x tableReenter t e pre pc live
  change run P x (t+4)=_ at go
  have f : P[e+4]?=some (.jump loop) := post 0 (by simp)
  have g : run P x (t+5)={run P x (t+4) with pc:=loop} := by
    rw [run,go];simp [step,controlState,tableReenter,NatCommand.apply,NatCommand.effect,live,pc,f]
  dsimp only;rw [g,go]
  refine ⟨rfl,live,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · simp [controlState,tableReenter,NatCommand.apply,NatCommand.effect,deg,factor]
  · simp [controlState,tableReenter,NatCommand.apply,NatCommand.effect,idx]
  · intro j h61 h62 h63 h65;simp [controlState,tableReenter,NatCommand.apply,NatCommand.effect,
      Function.update_of_ne,h61,h62,h63,h65]

end ANTLocal.Ch20.FastFactor
