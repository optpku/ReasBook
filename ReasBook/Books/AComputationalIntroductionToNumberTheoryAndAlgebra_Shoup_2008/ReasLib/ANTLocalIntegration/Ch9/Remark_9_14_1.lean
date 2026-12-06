/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Proposition_9_10_6

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal
namespace AntStatements.Ch9

/-- The Kalai variant tests every element of each actual RS trace except the
terminal 1. Fresh RFN trials repeat with acceptance probability g(m). -/
def kalaiExpectedPrimalityCalls (m : ℕ) : ℝ≥0∞ :=
  if hm : 2 ≤ m then
    (∫⁻ ns, ((ns.val.length - 1 : ℕ) : ℝ≥0∞) ∂(sourceRSPathLaw m (by omega)).toMeasure) /
      ENNReal.ofReal (sourceGFactor m)
  else 0

theorem kalai_primality_calls_bigO :
    IsBigO atTop (fun m : ℕ => (kalaiExpectedPrimalityCalls m).toReal)
      (fun m : ℕ => (m.size : ℝ)^2) := by sorry

/-! The source attributes the algorithm to Kalai and reports that Bach's earlier
algorithm used O(ell) primality tests. The earlier algorithm is cited there. -/

end AntStatements.Ch9
