/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The actual descending RS trace law implies both count independence and the source geometric factors. -/
theorem rs_count_independence (m : ℕ) (hm : 2 ≤ m) :
    let μ := (sourceRSPathLaw m (by omega)).toMeasure
    (∀ j : ℕ, 2 ≤ j → (∑' a : ℕ, (j : ℝ≥0∞)^(-(a : ℤ)) * (1 - (j : ℝ≥0∞)⁻¹)) = 1) ∧
    iIndepFun (fun j : {j : ℕ // 2 ≤ j ∧ j ≤ m} => sourceRSCount j.val) μ ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ m → ∀ a : ℕ,
      μ {ns | sourceRSCount j ns = a} =
        (j : ℝ≥0∞)^(-(a : ℤ)) * (1 - (j : ℝ≥0∞)⁻¹)) := by
  exact sourceRSVisitIndependence m (by omega)

end AntStatements.Ch9
