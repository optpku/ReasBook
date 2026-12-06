/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BlockExecution
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BootControls
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RoundGate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisInit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.DrawBasis
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.OutputCode
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.PositiveCertificate

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open ANTLocal.Computation
open ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine
open ANTLocal.Ch20.B2Machine (blockTrialCode blockTrialCode_length)

abbrev bootAt := 106
abbrev headAt := 124
abbrev drawAt := 127
abbrev passAt := 163
abbrev trialAt := 213
abbrev commitAt := 647
abbrev finishAt := 682

def b2Tape : Program :=
  basisInitCode ++ bootControlCode bootAt ++ headCode headAt finishAt ++ basisSampleCode drawAt ++
    passPrepareCode passAt headAt ++ deterministic (blockTrialCode trialAt commitAt) ++
    commitCode commitAt passAt ++ finishCode finishAt

structure TapeSites : Prop where
  input : Placed b2Tape 0 basisInitCode
  boot : Placed b2Tape bootAt (bootControlCode bootAt)
  head : Placed b2Tape headAt (headCode headAt finishAt)
  draw : Placed b2Tape drawAt (basisSampleCode drawAt)
  pass : Placed b2Tape passAt (passPrepareCode passAt headAt)
  trial : Placed b2Tape trialAt (deterministic (blockTrialCode trialAt commitAt))
  commit : Placed b2Tape commitAt (commitCode commitAt passAt)
  finish : Placed b2Tape finishAt (finishCode finishAt)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem b2Tape_sites : TapeSites := by
  have whole : Placed b2Tape 0 b2Tape := fun i _ => by simp
  simp only [b2Tape,List.append_assoc] at whole
  obtain ⟨input,tail⟩ := placed_append whole
  obtain ⟨boot,tail⟩ := placed_append tail
  obtain ⟨head,tail⟩ := placed_append tail
  obtain ⟨draw,tail⟩ := placed_append tail
  obtain ⟨pass,tail⟩ := placed_append tail
  obtain ⟨trial,tail⟩ := placed_append tail
  obtain ⟨commit,finish⟩ := placed_append tail
  exact ⟨input,boot,head,draw,pass,trial,commit,finish⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem b2Tape_positive : PositiveTape (RandomFieldRAM.deterministicCode b2Tape) :=
  positiveTape_of_check _ (by decide)

end ANTLocal.Ch20.Berlekamp.B2Machine
end
