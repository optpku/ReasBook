/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFCosets
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace AntStatements.Ch15

/-- The interval smooth-number count is not the square-source probability, even under the source preprocessing assumptions. -/
theorem square_and_interval_smoothness_are_different :
    SourceSEFValid 15 2 ∧ sourceSEFSquareSmoothProbability 15 2 = 1 ∧
    sourceSEFSmoothCount 2 15 = 4 ∧
    (sourceSEFSmoothCount 2 15 : ℝ) / 15 = 4 / 15 ∧
    sourceSEFSquareSmoothProbability 15 2 ≠ (sourceSEFSmoothCount 2 15 : ℝ) / 15 := by sorry

/-! The source lists three alternatives: assume a suitable bound for random squares (a practical heuristic),
prove the square-source version, or modify the experiment. The actual SEF construction takes the third route,
using fresh alpha,delta in the first relation and fixing the accepted delta thereafter. Neither probability is
here defined to equal the other; Theorem15.1 concerns the interval-source count only. -/
end AntStatements.Ch15

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 427.









-/
