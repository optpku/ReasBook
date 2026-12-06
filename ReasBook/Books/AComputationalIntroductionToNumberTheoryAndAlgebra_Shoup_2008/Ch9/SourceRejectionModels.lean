/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceExecutionModels
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

def sourceAcceptedLaw {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (p : PMF S) (A : Set S) (hA : 0 < p.toMeasure A) : PMF S :=
  ⟨fun s => if s ∈ A then p s / p.toMeasure A else 0, by exact (by
    apply ENNReal.summable.hasSum_iff.mpr
    have hfun : (fun s => if s ∈ A then p s / p.toMeasure A else 0) =
        fun s => A.indicator p s * (p.toMeasure A)⁻¹ := by
      funext s
      by_cases hs : s ∈ A <;> simp [hs, div_eq_mul_inv]
    rw [hfun, ENNReal.tsum_mul_right, ← p.toMeasure_apply_eq_tsum A]
    exact ENNReal.mul_inv_cancel hA.ne' (measure_ne_top _ _))⟩

/-- Exact joint distribution of the trial count and result of iid repeat-until acceptance. -/
def sourceRejectionLaw {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (p : PMF S) (A : Set S) (hA : 0 < p.toMeasure A) : PMF (ℕ × S) :=
  (sourceGeometric (p.toMeasure.real A) (by sorry) (by sorry)).bind fun n =>
    (sourceAcceptedLaw p A hA).map (fun s => (n + 1, s))

def sourceFirstAccept {Ω S : Type*} (draw : ℕ → Ω → S) (A : Set S) (ω : Ω) : ℕ :=
  sInf {n : ℕ | draw n ω ∈ A}

def sourceRejectionCost {Ω S : Type*} (draw : ℕ → Ω → S) (A : Set S) (cost : S → ℕ)
    (ω : Ω) : ℕ := ∑ i ∈ Finset.range (sourceFirstAccept draw A ω + 1), cost (draw i ω)

end AntStatements.Ch9
