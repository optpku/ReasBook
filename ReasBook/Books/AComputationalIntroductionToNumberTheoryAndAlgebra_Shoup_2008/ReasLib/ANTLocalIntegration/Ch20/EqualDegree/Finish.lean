/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.CopyFields
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.OutputFrame
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Scatter

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation

def finishCode (entry : ℕ) : Program :=
  copyFinalCode entry ++ naturalFinishCode (entry+18)

theorem finishCode_length (entry : ℕ) : (finishCode entry).length=37 := rfl

theorem finish_run {F : Type*} [Field F] (P : Program) (entry k q : ℕ)
    (f : F[X]) (parts : List F[X]) (s : State F) (loc : Placed P entry (finishCode entry))
    (pc : s.pc=entry) (live : s.status=.running) (fpos : 0 < f.natDegree)
    (controls : AgendaControls s (f.natDegree+1) k q parts.length parts.length)
    (pool : FactorPool s (f.natDegree+1) parts) (agenda : FactorAgenda f k parts []) :
    ∃ z, DetPath P s z (5+parts.length*(9+6*(k+1))+(6+(6*(parts.length-1)+1)+6+1)) ∧
      z.status=.done ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace ((128+parts.length)*(f.natDegree+1)) ∧
      FieldRAM.readOutput z=denseOutput parts k := by
  have positive : 0 < parts.length := by
    cases parts with
    | nil => simpa using fpos.trans_eq agenda.totalDegree.symm
    | cons p ps => simp
  have degrees (p : F[X]) (mem : p∈parts) : p.natDegree=k := (agenda.leaves p mem).2
  obtain ⟨copy,write⟩ := placed_append loc
  obtain ⟨m,cPath,mpc,mlive,mctrl,mops,mspace,cells⟩ :=
    copy_final_run P entry (f.natDegree+1) k q parts s copy pc live controls pool degrees agenda.outputBelowPool
  obtain ⟨z,nPath,header,fields,ops,space⟩ :=
    natural_finish_run P (entry+18) (f.natDegree+1) k q parts.length m write mpc mlive positive mctrl
  refine ⟨z,cPath.trans nPath,header.status,ops.trans mops,?_,?_⟩
  · rw [space]
    apply max_le mspace
    exact agenda.outputBelowPool.trans ((Nat.mul_le_mul_right (f.natDegree+1)
      (by omega : 128 ≤ 128+parts.length)).trans (le_max_right _ _))
  · apply output_of_read_rectangular z parts k degrees
    · simpa only [Nat.mul_comm] using header.naturalLength
    · exact header.fieldLength
    · intro i hi
      simpa only [Nat.mul_comm] using And.intro (header.width i hi) (header.multiplicity i hi)
    · rw [fields]
      exact cells

end ANTLocal.Ch20.EDFMachine
end
