/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRFNMass
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace AntStatements.Ch9

/-- The actual product mass is g(m)/t and the independent threshold is
accepted with conditional probability t/m. Summing gives mass g(m). -/
theorem rfn_first_acceptance_law (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    let μ := (sourceRFNTrialLaw m).toMeasure
    let H := sourceRFNAccept m
    μ.real H = sourceGFactor m ∧
    ∀ t : ℕ, 1 ≤ t → t ≤ m →
      let B := {o : SourceRSPath m × Fin m | (sourceRFNFactors o.1).prod = t}
      μ.real B = sourceGFactor m / t ∧
      μ.real (H ∩ B) / μ.real B = (t : ℝ) / m ∧
      μ.real (H ∩ B) = sourceGFactor m / m := by
  let μ := (sourceRFNTrialLaw m).toMeasure
  let H := sourceRFNAccept m
  have total : μ.real H = sourceGFactor m := by
    change (μ H).toReal = _
    rw [sourceRFN_accept_mass, sourceRFNGFactor_toReal]
  have hg0 : sourceGFactor m ≠ 0 := by
    rw [← total, measureReal_def]
    exact (ENNReal.toReal_pos (sourceRFNAccept_positive m).ne' (measure_ne_top _ _)).ne'
  refine ⟨total, fun t ht htm => ?_⟩
  let B := sourceRFNTrialProduct m t
  change μ.real B = _ ∧ μ.real (H ∩ B) / μ.real B = _ ∧ μ.real (H ∩ B) = _
  have raw : μ.real B = sourceGFactor m / t := by
    change (μ B).toReal = _
    rw [sourceRFN_trial_product_mass m t ht htm, ENNReal.toReal_div,
      sourceRFNGFactor_toReal, ENNReal.toReal_natCast]
  have accepted : μ.real (H ∩ B) = sourceGFactor m / m := by
    change (μ (H ∩ B)).toReal = _
    rw [sourceRFN_accepted_product_mass m t ht htm, ENNReal.toReal_div,
      sourceRFNGFactor_toReal, ENNReal.toReal_natCast]
  rw [raw, accepted]
  refine ⟨rfl, ?_, rfl⟩
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  field_simp

end AntStatements.Ch9
