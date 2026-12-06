/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Proposition_9_8_3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace AntStatements.Ch9

theorem jointOutputMass_eq_prod_inv_pow_one_sub_inv (m : ℕ) (hm : 2 ≤ m)
    (e : RSCountIndex m → ℕ) :
    (sourceRSPathLaw m (by omega)).toMeasure {ns | sourceRSCountVector ns = e} =
      ∏ j : RSCountIndex m, ((j.val : ℝ≥0∞)⁻¹)^e j * (1 - (j.val : ℝ≥0∞)⁻¹) := by
  rw [jointMass_eq_inv_mul_prod_inv_pow m hm e, ← sourceRSTelescope m (by omega), mul_comm]
  exact (Finset.prod_mul_distrib (s := Finset.univ)
    (f := fun j : RSCountIndex m => (j.val : ℝ≥0∞)⁻¹ ^ e j)
    (g := fun j : RSCountIndex m => (1 : ℝ≥0∞) - (j.val : ℝ≥0∞)⁻¹)).symm

end AntStatements.Ch9
