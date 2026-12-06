/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
public import Mathlib.Probability.ProductMeasure

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped BigOperators ENNReal Topology

namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The coupon collector draws fresh independent coupons for arbitrarily many
rounds. It stops when the collected set first has m elements. -/
def sourceCouponCount (m : ℕ) (draw : ℕ → Fin m) : ℕ :=
  sInf {n : ℕ | ((Finset.range n).image draw).card = m}

def sourceCouponMeasure (m : ℕ) (hm : 0 < m) : Measure (ℕ → Fin m) :=
  letI : NeZero m := ⟨hm.ne'⟩
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype (Fin m)).toMeasure)

def sourceCouponExpectation (m : ℕ) : ℝ :=
  if hm : 0 < m then
    (∫⁻ draw, (sourceCouponCount m draw : ℝ≥0∞) ∂sourceCouponMeasure m hm).toReal
  else 0

theorem source_coupon_mean (m : ℕ) (hm : 0 < m) :
    sourceCouponMeasure m hm {draw | ∃ n, ((Finset.range n).image draw).card = m} = 1 ∧
    (∫⁻ draw, (sourceCouponCount m draw : ℝ≥0∞) ∂sourceCouponMeasure m hm) =
      (m : ℝ≥0∞) * ∑ i ∈ Finset.range m, (i + 1 : ℝ≥0∞)⁻¹ := by sorry

theorem expected_loopIterations_asymptotic :
    sourceCouponExpectation ~[atTop] (fun m : ℕ => (m : ℝ) * Real.log m) := by sorry

end AntStatements.Ch9
