/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Proposition_9_8_2

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace AntStatements.Ch9

instance sourceRSCountIndexFintype (m : ℕ) : Fintype (RSCountIndex m) :=
  Fintype.ofEquiv (↥(Finset.Icc 2 m))
    (Equiv.subtypeEquivRight fun _ => Finset.mem_Icc)

theorem jointMass_eq_inv_mul_prod_inv_pow (m : ℕ) (hm : 2 ≤ m) (e : RSCountIndex m → ℕ) :
    (sourceRSPathLaw m (by omega)).toMeasure {ns | sourceRSCountVector ns = e} =
      (m : ℝ≥0∞)⁻¹ * ∏ j : RSCountIndex m, (j.val : ℝ≥0∞)⁻¹ ^ e j := by
  let equiv := sourceRSCountEquiv m (by omega)
  have hpre : {ns : SourceRSPath m | sourceRSCountVector ns = e} = {equiv.symm e} := by
    change {ns : SourceRSPath m | equiv ns = e} = _
    ext ns
    simp [← equiv.apply_eq_iff_eq]
  rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change sourceRSTraceWeight m (equiv.symm e).val = _
  rw [sourceRSTraceWeight_count]
  change (m : ℝ≥0∞)⁻¹ * (∏ j : RSCountIndex m, (j.val : ℝ≥0∞)⁻¹ ^ equiv (equiv.symm e) j) = _
  rw [equiv.apply_symm_apply]

end AntStatements.Ch9
