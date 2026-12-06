/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.AgendaMachine
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SampledFastTrial
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor.Agenda
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine EqualDegreeOutput CantorZassenhaus CompactFactor
open scoped ENNReal

def program : Program := fastTape sampledFastTrialCode

theorem program_sites : FastSites program sampledFastTrialCode :=
  fast_sites _ (sampledFastTrial_length false evenPC splitPC)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem program_positive : PositiveTape (RandomFieldRAM.deterministicCode program) :=
  positiveTape_of_check _ (by decide)

end ANTLocal.Ch20.FastFactor.Agenda
end
