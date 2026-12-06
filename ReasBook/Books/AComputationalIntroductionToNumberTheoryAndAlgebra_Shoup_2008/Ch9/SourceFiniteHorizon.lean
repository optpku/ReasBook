/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_7

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- A complete horizon includes the instruction that first executes halt. -/
def sourceHorizonComplete {S : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (start : S) (word : List Bool) : Prop :=
  ∃ i < word.length, kind (sourceDriveWord kind next start (word.take i)) = .halt

def sourceHorizonTime {S : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (start : S) (word : List Bool) : ℕ :=
  if sourceHorizonComplete kind next start word then
    sInf {i | kind (sourceDriveWord kind next start (word.take i)) = .halt} + 1
  else word.length

def sourceHorizonOutput {S Y : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (readOutput : S → Y) (start : S) (word : List Bool) : Option Y :=
  if sourceHorizonComplete kind next start word then
    some (readOutput (sourceDriveWord kind next start word))
  else none

def sourceFiniteOutputMass {S Y : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (readOutput : S → Y) (start : S) (k : ℕ) (y : Y) : ℝ≥0∞ :=
  ∑ w : Fin k → Bool, (PMF.uniformOfFintype (Fin k → Bool)) w *
    if sourceHorizonOutput kind next readOutput start (List.ofFn w) = some y then 1 else 0

def sourceFiniteExpectedTime {S : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (start : S) (k : ℕ) : ℝ≥0∞ :=
  ∑ w : Fin k → Bool, (PMF.uniformOfFintype (Fin k → Bool)) w *
    sourceHorizonTime kind next start (List.ofFn w)

end AntStatements.Ch9
