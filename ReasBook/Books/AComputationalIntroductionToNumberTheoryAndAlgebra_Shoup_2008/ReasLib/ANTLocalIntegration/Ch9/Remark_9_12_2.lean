/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceLanguageRecognition

@[expose] public section
noncomputable section
open scoped ENNReal
namespace AntStatements.Ch9
open ANTLocal.RandomIntRAM

/-- An algorithm approximates f when its genuine bit-string output equals
f(x) with probability at least 1−epsilon, uniformly over all inputs. -/
def sourceApproximateComputes (p : Program) (f : BitString → BitString) : Prop :=
  NoOracle p ∧ ∃ ε : ℝ≥0∞, ε < 1 / 2 ∧ ∀ x,
    outcomeProbability p noOracles (sourceBitStringEncoding x)
      (fun out => ∃ y, out = sourceBitStringEncoding y) = 1 ∧
    1 - ε ≤ outcomeProbability p noOracles (sourceBitStringEncoding x)
      (· = sourceBitStringEncoding (f x))

theorem source_approximate_error_bound (p : Program) (f : BitString → BitString)
    (h : sourceApproximateComputes p f) :
    ∃ ε : ℝ≥0∞, ε < 1 / 2 ∧ ∀ x,
      outcomeProbability p noOracles (sourceBitStringEncoding x)
        (· ≠ sourceBitStringEncoding (f x)) ≤ ε := by sorry

end AntStatements.Ch9
