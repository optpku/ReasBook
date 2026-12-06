/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddRandomTrial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BootControls
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Factorization
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Dispatch
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.TrialCode
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.PositiveCertificate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Replace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Finish
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.RandomLift

@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open ANTLocal.Computation
open ANTLocal.Ch20.EqualDegreeOutput

open EDFMachine

def logPrep : List NatCommand :=
  [.constant Berlekamp.B2Machine.twoReg 2, .constant binaryWidthReg 0,
   .copy Berlekamp.B2Machine.halvingReg cardReg]

def oddWidthCode (entry : ℕ) : Program :=
  controlCode logPrep ++ Berlekamp.B2Machine.halvingCode (entry+3)

abbrev oddReplace := 405
abbrev oddFinish := 438

def oddTape : Program :=
  edfBootCode 0 ++ oddWidthCode 20 ++ dispatchCode edfHead oddFinish edfPrepare ++
    prepareCode edfPrepare ++ drawWindowCode edfDraw edfTrial ++
    deterministic (oddTrialCode edfTrial oddReplace) ++
    replaceCode oddReplace edfHead ++ finishCode oddFinish

structure OddTapeSites : Prop where
  startup : Placed oddTape 0 (edfBootCode 0)
  width : Placed oddTape 20 (oddWidthCode 20)
  dispatch : Placed oddTape edfHead (dispatchCode edfHead oddFinish edfPrepare)
  prepare : Placed oddTape edfPrepare (prepareCode edfPrepare)
  draw : Placed oddTape edfDraw (drawWindowCode edfDraw edfTrial)
  trial : Placed oddTape edfTrial (deterministic (oddTrialCode edfTrial oddReplace))
  commit : Placed oddTape oddReplace (replaceCode oddReplace edfHead)
  finish : Placed oddTape oddFinish (finishCode oddFinish)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem oddTape_sites : OddTapeSites := by
  have origin : Placed oddTape 0 oddTape := fun i _ => by simp
  simp only [oddTape,List.append_assoc] at origin
  obtain ⟨s,h⟩ := placed_append origin
  obtain ⟨w,h⟩ := placed_append h
  obtain ⟨r,h⟩ := placed_append h
  obtain ⟨p,h⟩ := placed_append h
  obtain ⟨a,h⟩ := placed_append h
  obtain ⟨t,h⟩ := placed_append h
  obtain ⟨c,f⟩ := placed_append h
  exact ⟨s,w,r,p,a,t,c,f⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem oddTape_positive : PositiveTape (RandomFieldRAM.deterministicCode oddTape) :=
  positiveTape_of_check _ (by decide)

end ANTLocal.Ch20.CantorZassenhaus
end
