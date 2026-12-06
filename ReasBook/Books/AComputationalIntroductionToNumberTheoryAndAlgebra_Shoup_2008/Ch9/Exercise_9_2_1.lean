/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_7

@[expose] public section
noncomputable section
open scoped ENNReal
local instance : MeasurableSpace (List Bool) := ⊤
local instance : MeasurableSingletonClass (List Bool) := ⟨by intro; trivial⟩
namespace AntStatements.Ch9

/-- The actual exact-path law assigns the full cylinder mass whenever the driving
prefix has no proper exact prefix. -/
theorem source_initialSegment_mass {S Y : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (readOutput : S → Y) (start : S)
    (h : sourceHaltingMass (sourceExactDrivenWords kind next start) = 1)
    (lam : List Bool)
    (hPrefix : ∀ u : List Bool, u <+: lam → u.length < lam.length →
      u ∉ sourceExactDrivenWords kind next start) :
    (sourceExecLaw (sourceDrivenWordProgram kind next readOutput) start h).toMeasure
      {w | lam <+: w.val} = (2 : ℝ≥0∞) ^ (-(lam.length : ℤ)) := by sorry

end AntStatements.Ch9
