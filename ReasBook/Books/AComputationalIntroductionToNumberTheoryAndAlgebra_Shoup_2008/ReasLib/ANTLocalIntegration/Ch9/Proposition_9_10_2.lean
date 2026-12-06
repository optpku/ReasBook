/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Proposition_9_10_1
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRFNMass
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace AntStatements.Ch9

theorem rfn_first_conditional_product_uniform (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    let μ := (sourceRFNTrialLaw m).toMeasure
    μ.real (sourceRFNAccept m ∩
      {o : SourceRSPath m × Fin m | (sourceRFNFactors o.1).prod = t}) /
        μ.real (sourceRFNAccept m) = 1 / (m : ℝ) := by
  obtain ⟨total, mass⟩ := rfn_first_acceptance_law m hm
  have accepted := (mass t ht htm).2.2
  dsimp only at total accepted ⊢
  rw [accepted, total]
  have hg0 : sourceGFactor m ≠ 0 := by
    rw [← total, measureReal_def]
    exact (ENNReal.toReal_pos (sourceRFNAccept_positive m).ne' (measure_ne_top _ _)).ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  field_simp

end AntStatements.Ch9
