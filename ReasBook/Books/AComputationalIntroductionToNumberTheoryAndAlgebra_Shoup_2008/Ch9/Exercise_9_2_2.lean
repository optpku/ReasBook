/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceFiniteHorizon

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The finite uniform horizon returns bottom until a halt is observed and charges
min(actual first-halt time, horizon). Its output masses and mean times increase
to the exact-path output law and expected actual instruction count. -/
theorem source_finite_horizon_limits {S Y : Type*} (kind : S → SourceDriverKind)
    (next : Bool → S → S) (readOutput : S → Y) (start : S)
    (h : sourceHaltingMass (sourceExactDrivenWords kind next start) = 1) :
    let A := sourceDrivenWordProgram kind next readOutput
    let p := sourceExecLaw A start h
    (∀ y : Y, Monotone (fun k => sourceFiniteOutputMass kind next readOutput start k y) ∧
      Tendsto (fun k => sourceFiniteOutputMass kind next readOutput start k y) atTop
        (𝓝 (∑' w : A.paths start, if A.output start w.val = y then p w else 0))) ∧
    Monotone (sourceFiniteExpectedTime kind next start) ∧
    Tendsto (sourceFiniteExpectedTime kind next start) atTop
      (𝓝 (sourceExpectedRuntime A start)) := by sorry

end AntStatements.Ch9
