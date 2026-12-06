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

/-- The count variables come from the real RS path law; Oj+1 is the one-based geometric trial count. -/
theorem rs_geometric_occurrence_counts (m : ℕ) (hm : 2 ≤ m) :
    let p := sourceRSPathLaw m (by omega)
    iIndepFun (fun j : {j : ℕ // 2 ≤ j ∧ j ≤ m} => sourceRSCount j.val) p.toMeasure ∧
    ∀ j : ℕ, 2 ≤ j → j ≤ m → ∀ a : ℕ,
      p.toMeasure.real {ns | sourceRSCount j ns + 1 = a + 1} =
        ((j : ℝ)⁻¹)^a * (1 - (j : ℝ)⁻¹) := by
  have hs := sourceRSVisitIndependence m (by omega)
  refine ⟨hs.2.1, ?_⟩
  intro j hj hjm a
  have hset : {ns : SourceRSPath m | sourceRSCount j ns + 1 = a + 1} =
      {ns : SourceRSPath m | sourceRSCount j ns = a} := by ext ns; simp
  have hj' : (1 : ℝ≥0∞) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hjinv : (j : ℝ≥0∞)⁻¹ ≤ 1 := by simpa using (ENNReal.inv_le_inv.mpr hj')
  change ((sourceRSPathLaw m (by omega)).toMeasure.real
      {ns | sourceRSCount j ns + 1 = a + 1}) = _
  rw [hset, Measure.real, hs.2.2 j hj hjm a, ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hjinv ENNReal.one_ne_top]
  simp

end AntStatements.Ch9
