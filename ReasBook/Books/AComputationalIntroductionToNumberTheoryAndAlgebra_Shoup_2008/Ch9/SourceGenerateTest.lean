/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace AntStatements.Ch9.GenerateTest

attribute [local instance] Classical.propDecidable

/-- A generator divergence, a test divergence after drawing a value, or a completed
iteration with its Boolean decision and elapsed time. -/
abbrev Trial (Y : Type*) := Option (Y × Option (Bool × ℕ))

/-- One iteration runs the test on the actual generator output with fresh randomness.
The recorded cost includes both subruns and the loop's fixed bookkeeping overhead. -/
def trialLaw {Y : Type*} (generator : PMF (Option (Y × ℕ)))
    (test : Y → PMF (Option (Bool × ℕ))) (overhead : ℕ) : PMF (Trial Y) :=
  generator.bind fun
    | none => PMF.pure none
    | some (y, a) => (test y).map fun
      | none => some (y, none)
      | some (b, t) => some (y, some (b, a + t + overhead))

def possibleOutputs {Y : Type*} (generator : PMF (Option (Y × ℕ))) : Set Y :=
  {y | ∃ a : ℕ, 0 < generator (some (y, a))}

def acceptedOutput {Y : Type*} : Trial Y → Option Y
  | some (y, some (true, _)) => some y
  | _ => none

def rejected {Y : Type*} : Trial Y → Prop
  | some (_, some (false, _)) => True
  | _ => False

def elapsed {Y : Type*} : Trial Y → ℝ≥0∞
  | some (_, some (_, t)) => t
  | _ => ⊤

/-- The loop can continue only after a completed rejection. A divergent subrun
therefore prevents any later scheduled draw from being used. -/
def terminalIndex {Ω Y : Type*} (draw : ℕ → Ω → Trial Y) (ω : Ω) : ℕ :=
  sInf {i | ¬ rejected (draw i ω)}

def halts {Ω Y : Type*} (draw : ℕ → Ω → Trial Y) (ω : Ω) : Prop :=
  ∃ i y, acceptedOutput (draw i ω) = some y ∧ ∀ j < i, rejected (draw j ω)

def firstHaltingEvent {Ω Y : Type*} (draw : ℕ → Ω → Trial Y) : Set Ω :=
  {ω | ∃ y, acceptedOutput (draw 0 ω) = some y}

def iterationCount {Ω Y : Type*} (draw : ℕ → Ω → Trial Y) (ω : Ω) : Option ℕ :=
  if _h : halts draw ω then some (terminalIndex draw ω + 1) else none

def totalTime {Ω Y : Type*} (draw : ℕ → Ω → Trial Y) (ω : Ω) : ℝ≥0∞ :=
  if _h : halts draw ω then
    ∑ i ∈ Finset.range (terminalIndex draw ω + 1), elapsed (draw i ω)
  else ⊤

def output {Ω Y : Type*} (draw : ℕ → Ω → Trial Y) (ω : Ω) : Option Y :=
  if _h : halts draw ω then acceptedOutput (draw (terminalIndex draw ω) ω) else none

def firstTime {Ω Y : Type*} (draw : ℕ → Ω → Trial Y) (ω : Ω) : ℝ≥0∞ :=
  elapsed (draw 0 ω)

def firstDraw {Ω Y : Type*} (draw : ℕ → Ω → Trial Y) (ω : Ω) : Option Y :=
  (draw 0 ω).map Prod.fst

end AntStatements.Ch9.GenerateTest
