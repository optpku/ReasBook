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

/-- Actual independent uniformly sampled words of lengths1,2,...; stop at the first all-zero word. -/
theorem increasing_word_length_loop_nontermination {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (i : ℕ) → Ω → (Fin (i + 1) → Bool))
    (hX : ∀ i, Measurable (X i))
    (huniform : ∀ i w, μ {ω | X i ω = w} = (2 : ℝ≥0∞)^(-((i+1 : ℕ) : ℤ)))
    (hind : iIndepFun X μ) :
    let survival := fun n => μ.real {ω | ∀ i : Fin (n - 1), X i.val ω ≠ (fun _ => false)}
    (∀ n : ℕ, 1 ≤ n → survival n =
      ∏ i ∈ Finset.Icc 1 (n - 1), (1 - (2 : ℝ)^(-(i : ℤ)))) ∧
    (∀ n : ℕ, 1 ≤ n → Real.exp (-2) ≤ survival n) ∧
    (∃ β : ℝ, Real.exp (-2) ≤ β ∧ Tendsto survival atTop (nhds β)) ∧
    Real.exp (-2) ≤ μ.real {ω | ∀ i, X i ω ≠ (fun _ => false)} ∧
    (∀ i, 0 < μ.real {ω | X i ω = (fun _ => false)}) := by sorry

end AntStatements.Ch9
