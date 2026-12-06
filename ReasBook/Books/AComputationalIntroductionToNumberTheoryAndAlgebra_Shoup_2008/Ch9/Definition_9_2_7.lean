/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceExecutionModels
@[expose] public section
noncomputable section
open scoped ENNReal

namespace AntStatements.Ch9

/-- The instruction kind determines whether a path bit is read. -/
inductive SourceDriverKind
  | ordinary
  | random
  | halt
  deriving DecidableEq

/-- Every word position advances one instruction, and ordinary instructions ignore the bit. -/
def sourceDriveWord {S : Type*} (kind : S → SourceDriverKind) (next : Bool → S → S)
    (start : S) (word : List Bool) : S :=
  word.foldl (fun s b => match kind s with
    | .ordinary => next false s
    | .random => next b s
    | .halt => s) start

/-- Exactness means that the first halt is executed at the last position. -/
def sourceExactDrivenWords {S : Type*} (kind : S → SourceDriverKind) (next : Bool → S → S)
    (start : S) : Set (List Bool) :=
  {word | ∃ (prior : List Bool) (b : Bool), word = prior ++ [b] ∧
    kind (sourceDriveWord kind next start prior) = .halt ∧
    ∀ i < prior.length, kind (sourceDriveWord kind next start (prior.take i)) ≠ .halt}

/-- The output is read from the machine state reached by the driving word. -/
def sourceDrivenWordProgram {S Y : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (readOutput : S → Y) : SourceWordProgram S Y where
  paths := sourceExactDrivenWords kind next
  output := fun start word => readOutput (sourceDriveWord kind next start word)
  prefix_free := by sorry

/-- On the exact-path distribution, the joint variables record executed length and actual output. -/
def sourceDrivenTimeOutputLaw {S Y : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (readOutput : S → Y) (start : S)
    (h : sourceHaltingMass (sourceExactDrivenWords kind next start) = 1) : PMF (ℕ × Y) :=
  (sourceExecLaw (sourceDrivenWordProgram kind next readOutput) start h).map
    fun w => (w.val.length, readOutput (sourceDriveWord kind next start w.val))

theorem sourceDrivenTimeOutput_spec {S Y : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (readOutput : S → Y) (start : S)
    (h : sourceHaltingMass (sourceExactDrivenWords kind next start) = 1) :
    let A := sourceDrivenWordProgram kind next readOutput
    let law := sourceExecLaw A start h
    (∀ w : A.paths start, law w = (2 : ℝ≥0∞) ^ (-(w.val.length : ℤ))) ∧
    (∀ w : A.paths start, A.output start w.val =
      readOutput (sourceDriveWord kind next start w.val)) := by sorry

end AntStatements.Ch9
