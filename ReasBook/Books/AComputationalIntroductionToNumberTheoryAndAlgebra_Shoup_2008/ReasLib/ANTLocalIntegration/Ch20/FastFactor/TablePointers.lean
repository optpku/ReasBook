/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableSelector
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.NaturalCode
import Mathlib.Tactic

/-! Compute the packed table addresses from the degree on the deterministic
machine. The saved baby rows include the degree-zero row `X`. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation.FieldRAM EDFMachine

/-- With `n` coefficient cells per row, find giant row `(k-1)/m` and
baby row `m-1-(k-1)%m`. The selector reads the resulting pointers. -/
def tableNavigation : List NatCommand :=
  [.constant 75 1, .sub 80 79 75, .div 81 80 78, .mul 73 81 72, .add 73 68 73,
   .mul 81 78 81, .sub 81 80 81, .sub 80 78 75, .sub 81 80 81, .mul 74 81 72,
   .add 74 69 74, .constant 71 0]

def tablePointersCode : ANTLocal.Computation.FieldRAM.Program :=
  tableNavigation.map NatCommand.emit

attribute [local irreducible] run

theorem table_controls_run {F : Type*} [Ring F] (P : ANTLocal.Computation.FieldRAM.Program)
    (x : Input F) (cs : List NatCommand) (t e : ℕ)
    (placed : ∀ j < cs.length, P[e+j]?=(cs.map NatCommand.emit)[j]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running) :
    run P x (t+cs.length)=controlState cs (run P x t) := by
  induction cs generalizing t e with
  | nil => simp [controlState]
  | cons cmd cs ih =>
    have pick : P[e]?=some cmd.emit := by simpa using placed 0 (by simp)
    have one : run P x (t+1)=cmd.apply (run P x t) := by
      rw [run,step,if_neg (not_not_intro live),pc,pick]
      cases cmd <;> rfl
    have rest j (hj : j < cs.length) : P[(e+1)+j]?=(cs.map NatCommand.emit)[j]? := by
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using placed (j+1) (by simpa using hj)
    have atRest := ih (t+1) (e+1) rest (by rw [one];simp [NatCommand.apply, pc]) (by rw [one]; exact live)
    rw [show t+(cmd::cs).length=t+1+cs.length by simp;omega,atRest,one]
    rfl

/-- Exact register state established by the twelve natural instructions. -/
theorem table_pointers_run {F : Type*} [Ring F] (P : ANTLocal.Computation.FieldRAM.Program)
    (x : Input F) (t e m k n A B : ℕ)
    (site : ∀ u < 12, P[e+u]? = tablePointersCode[u]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (degree : (run P x t).naturals 79=k) (block : (run P x t).naturals 78=m)
    (row : (run P x t).naturals 72=n) (giants : (run P x t).naturals 68=A)
    (babies : (run P x t).naturals 69=B) :
    let s := run P x t
    let z := run P x (t+12)
    z.pc=e+12 ∧ z.status=.running ∧ z.naturals 71=0 ∧ z.naturals 72=n ∧
    z.naturals 73=A+(giantIndex m k-1)*n ∧ z.naturals 74=B+babyIndex m k*n ∧
    z.naturals 75=1 ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
    ∀ j, j≠71 → j≠73 → j≠74 → j≠75 → j≠80 → j≠81 → z.naturals j=s.naturals j := by
  have exec := table_controls_run P x tableNavigation t e site pc live
  have len : tableNavigation.length=12 := rfl
  rw [len] at exec
  dsimp only
  rw [exec]
  obtain ⟨hp,hl,hf,ho,hs⟩ := controlledState_frame tableNavigation (run P x t)
  refine ⟨hp.trans (by rw [pc,len]),hl.trans live,?_,?_,?_,?_,?_,hf,ho,hs,?_⟩
  · rfl
  · simpa [controlState,tableNavigation,NatCommand.apply,NatCommand.effect] using row
  · simp [controlState,tableNavigation,NatCommand.apply,NatCommand.effect,degree,block,row,giants,giantIndex]
  · simp [controlState,tableNavigation,NatCommand.apply,NatCommand.effect,degree,block,row,babies,babyIndex,
      Nat.mod_eq_sub_mul_div]
  · rfl
  · intro j h71 h73 h74 h75 h80 h81
    simp [controlState,tableNavigation,NatCommand.apply,NatCommand.effect,Function.update_of_ne,
      h71,h73,h74,h75,h80,h81]

end ANTLocal.Ch20.FastFactor
