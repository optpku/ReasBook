/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.State
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Commit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddStartup
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open ANTLocal.Computation EDFMachine EqualDegreeOutput CantorZassenhaus

abbrev expandPC := 68
abbrev prepPC := 83
abbrev drawPC := 122
abbrev trialPC := 128
abbrev splitPC := 452
abbrev commitPC := 463
abbrev finishPC := 486
abbrev oldDegree := 429

def rootPorts : List NatCommand :=
  [.constant slotAdr 160,.mul slotAdr slotAdr strideReg,.sub leftLen strideReg ctlOne,.add stopAdr slotAdr leftLen,
   .constant leafCount 0,.constant indexReg 20000,.add indexReg indexReg slotAdr,.store indexReg leftLen,
   .copy moveSrc poolReg,.copy moveDst slotAdr,.copy moveCount leftLen]
def initialPart : Program := controlCode rootPorts ++
   (deterministic (moveCode 38) ++ List.replicate 16 (det (.jump headPC)))
def selectWidth : List NatCommand := [.constant indexReg 20000,.add indexReg indexReg slotAdr,.load leftLen indexReg]
def selectPart : Program := [det (.branchNatEq slotAdr stopAdr finishPC 61)] ++
  (controlCode selectWidth ++ deterministic [.branchNatEq leftLen commonReg 65 expandPC,
    .natAdd slotAdr slotAdr leftLen,.natAdd leafCount leafCount ctlOne,.jump headPC])
def trialPart (odd : Bool) : Program :=
  if odd then deterministic (oddTrialCode trialPC splitPC) else deterministic (traceTrialCode trialPC splitPC) ++
    List.replicate 129 (det (.jump splitPC))
def findInputs : List NatCommand := [.constant leftAdr 0,.constant rightAdr 10,.mul rightAdr rightAdr oldDegree,
  .constant indexReg 2,.add rightAdr rightAdr indexReg,.add rightAdr rightAdr 8,.copy leftLen 8,.sub rightLen oldDegree 8]
def commitPart : Program :=
  deterministic [.natSub oldDegree currentWidthReg ctlOne,.branchNatEq 8 ctlZero headPC 454,
    .branchNatEq 8 oldDegree headPC 455] ++
    (controlCode findInputs ++ (splitCode commitPC ++ [det (.jump headPC)]))
def tape (odd : Bool) : Program :=
  edfBootCode 0 ++ (oddWidthCode 20 ++ (initialPart ++ (selectPart ++ (expansionCode expandPC ++
    (prepareCode prepPC ++ (drawWindowCode drawPC trialPC ++ (trialPart odd ++ (commitPart ++ haltCode finishPC))))))))

structure Sites (odd : Bool) : Prop where
  start : Placed (tape odd) 0 (edfBootCode 0)
  width : Placed (tape odd) 20 (oddWidthCode 20)
  init : Placed (tape odd) 27 initialPart
  select : Placed (tape odd) headPC selectPart
  expand : Placed (tape odd) expandPC (expansionCode expandPC)
  prep : Placed (tape odd) prepPC (prepareCode prepPC)
  draw : Placed (tape odd) drawPC (drawWindowCode drawPC trialPC)
  tryPart : Placed (tape odd) trialPC (trialPart odd)
  split : Placed (tape odd) splitPC commitPart
  done : Placed (tape odd) finishPC (haltCode finishPC)

/-- Sites shared by compact agendas with a different arithmetic trial. -/
structure AgendaSites (P : Program) : Prop where
  start : Placed P 0 (edfBootCode 0)
  width : Placed P 20 (oddWidthCode 20)
  init : Placed P 27 initialPart
  select : Placed P headPC selectPart
  expand : Placed P expandPC (expansionCode expandPC)
  prep : Placed P prepPC (prepareCode prepPC)
  draw : Placed P drawPC (drawWindowCode drawPC trialPC)
  split : Placed P splitPC commitPart
  done : Placed P finishPC (haltCode finishPC)

theorem Sites.agenda {mode : Bool} (h : Sites mode) : AgendaSites (tape mode) :=
  ⟨h.start,h.width,h.init,h.select,h.expand,h.prep,h.draw,h.split,h.done⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem sites (odd : Bool) : Sites odd := by
  have h : Placed (tape odd) 0 (tape odd) := fun i _ => by simp
  unfold tape at h
  obtain ⟨a,h⟩ := placed_append h
  obtain ⟨b,h⟩ := placed_append h
  obtain ⟨c,h⟩ := placed_append h
  obtain ⟨d,h⟩ := placed_append h
  obtain ⟨g,h⟩ := placed_append h
  obtain ⟨u,h⟩ := placed_append h
  obtain ⟨v,h⟩ := placed_append h
  obtain ⟨w,h⟩ := placed_append h
  obtain ⟨s,z⟩ := placed_append h
  have trialLength : (trialPart odd).length=324 := by
    cases odd
    · simp [trialPart,deterministic,traceTrialCode_length]
    · rfl
  rw [trialLength] at s z
  exact ⟨a,b,c,d,g,u,v,w,s,z⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
theorem positive_tape (odd : Bool) : PositiveTape (RandomFieldRAM.deterministicCode (tape odd)) := by
  cases odd <;> exact positiveTape_of_check _ (by decide)

end ANTLocal.Ch20.CompactFactor
end
