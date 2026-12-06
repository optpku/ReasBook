/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Tape
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Checkpoint
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.TraceInterface

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation

variable {F : Type*} [Field F] [Fintype F]

noncomputable def splitValue (g : F[X]) (k : ℕ) (a : Fin g.natDegree → F) : F[X] :=
  (binaryTracePolynomial (F:=F) (fieldWidth F) k).comp (ANTLocal.Ch18.boundedPolynomial a)

/-- State of the physical loop when all coefficients of the selected block
have been sampled and its arithmetic continuation is about to run. -/
structure DrawnContext (f g : F[X]) (k n : ℕ) (before : State F)
    (done tail : List F[X]) (u : State F × ℕ) (a : Fin g.natDegree → F) : Prop where
  pc : u.1.pc=edfTrial
  live : u.1.status=.running
  draws : u.2=n+g.natDegree
  charge : u.1.fieldOps=before.fieldOps
  space : u.1.fieldSpace≤layoutBudget f
  ports : TracePorts u.1 g.natDegree
  mem : TraceMemory u.1 g.natDegree g (ANTLocal.Ch18.boundedPolynomial a) 0
  count : u.1.naturals 131=fieldWidth F*k
  controls : AgendaControls u.1 (blockWidth f) k (fieldCard F) done.length (done++g::tail).length
  pool : FactorPool u.1 (blockWidth f) (done++g::tail)
  gap : GapZero u.1 (blockWidth f)
  width : u.1.naturals binaryWidthReg=fieldWidth F
  current : u.1.naturals currentWidthReg=g.natDegree+1
  memory : FiniteMemory u.1

end ANTLocal.Ch20.EDFMachine
end
