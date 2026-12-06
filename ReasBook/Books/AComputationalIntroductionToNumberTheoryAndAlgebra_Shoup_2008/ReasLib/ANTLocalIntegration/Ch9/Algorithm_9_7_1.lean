/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored

@[expose] public section
noncomputable section
open scoped ENNReal
namespace AntStatements.Ch9

/-- RS uses the exact trace law of fresh uniform positive draws up to the
previous value, ending at its first 1. The initial value is m. -/
theorem sourceRS_trace_algorithm (m : ℕ) (hm : 2 ≤ m) (ns : SourceRSPath m) :
    ∃ a rest, ns.val = a :: rest ∧ 1 ≤ a ∧ a ≤ m ∧
      (a = 1 → rest = []) ∧ (a ≠ 1 → sourceRSValid a rest) ∧
      sourceRSPathLaw m (by omega) ns = (m : ℝ≥0∞)⁻¹ * sourceRSTraceWeight a rest := by sorry

end AntStatements.Ch9
