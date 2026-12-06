/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Shadow
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation.FieldRAM

/-- For a closed assembled tape this check produces the control-target
property by reducing a finite list of instructions. -/
def positiveTargetCheck : Instr → Bool
  | .branchNatEq _ _ yes no | .branchNatLt _ _ yes no | .branchFieldZero _ yes no =>
      decide (0<yes ∧ 0<no)
  | .jump target => decide (0<target)
  | _ => true

theorem positiveTarget_of_check (op : Instr) (check : positiveTargetCheck op=true) :
    PositiveTarget op := by
  cases op <;> simpa [positiveTargetCheck,PositiveTarget] using check

def positiveTapeCheck (code : Program) : Bool :=
  (code.drop 1).all positiveTargetCheck

theorem positiveTape_of_check (code : Program) (check : positiveTapeCheck code=true) :
    PositiveTape code := by
  intro i hi op fetch
  have hasOp : op∈code.drop 1 :=
    List.mem_iff_getElem?.2 ⟨i-1,by
      rw [List.getElem?_drop,show 1+(i-1)=i by omega]
      exact fetch⟩
  exact positiveTarget_of_check op ((List.all_eq_true.mp check) op hasOp)

end ANTLocal.Ch20.EDFMachine
end
