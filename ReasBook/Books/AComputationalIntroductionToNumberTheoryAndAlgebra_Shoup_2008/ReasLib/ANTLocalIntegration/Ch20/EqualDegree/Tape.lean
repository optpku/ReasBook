/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Dispatch
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.TrialCode
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.PositiveCertificate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Replace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Finish
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.RandomLift

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation
open ANTLocal.Ch20.EqualDegreeOutput

abbrev edfHead := 27
abbrev edfPrepare := 36
abbrev edfDraw := 75
abbrev edfTrial := 81
abbrev edfReplace := 276
abbrev edfFinish := 309

def factorTape : Program :=
  edfBootCode 0 ++ widthCode 20 ++ dispatchCode edfHead edfFinish edfPrepare ++
    prepareCode edfPrepare ++ drawWindowCode edfDraw edfTrial ++
    deterministic (traceTrialCode edfTrial edfReplace) ++
    replaceCode edfReplace edfHead ++ finishCode edfFinish

structure FactorTapeSites : Prop where
  startup : Placed factorTape 0 (edfBootCode 0)
  width : Placed factorTape 20 (widthCode 20)
  dispatch : Placed factorTape edfHead (dispatchCode edfHead edfFinish edfPrepare)
  prepare : Placed factorTape edfPrepare (prepareCode edfPrepare)
  draw : Placed factorTape edfDraw (drawWindowCode edfDraw edfTrial)
  trial : Placed factorTape edfTrial (deterministic (traceTrialCode edfTrial edfReplace))
  commit : Placed factorTape edfReplace (replaceCode edfReplace edfHead)
  finish : Placed factorTape edfFinish (finishCode edfFinish)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem factorTape_sites : FactorTapeSites := by
  have origin : Placed factorTape 0 factorTape := fun i _ => by simp
  simp only [factorTape,List.append_assoc] at origin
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
theorem factorTape_positive : PositiveTape (RandomFieldRAM.deterministicCode factorTape) :=
  positiveTape_of_check _ (by decide)

end ANTLocal.Ch20.EDFMachine
end
