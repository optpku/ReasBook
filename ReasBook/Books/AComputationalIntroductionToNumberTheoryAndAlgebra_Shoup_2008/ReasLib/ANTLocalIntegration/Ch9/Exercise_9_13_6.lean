/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceLanguageRecognition
public import Mathlib.Order.Filter.Basic

@[expose] public section
open Filter
open scoped ENNReal
namespace AntStatements.Ch9

/-- There are finitely many short bit strings outside the eventual gap
assumption. The thresholds and costs are those of the source's actual recognizer. -/
theorem recognizers_of_inverse_polynomial_acceptance_gap (L : BitLanguage)
    (p : ANTLocal.RandomIntRAM.Program) (htime : sourceExpectedBooleanTime p)
    (α : ℚ) (c : ℕ) (hα : 0 ≤ α) (hα1 : α < 1) (hc : 0 < c)
    (hgap : ∀ᶠ n : ℕ in atTop, ∀ x : BitString, x.length = n →
      (x ∉ L → sourceAcceptProbability p x ≤ ENNReal.ofReal (α : ℝ)) ∧
      (x ∈ L → ENNReal.ofReal ((α : ℝ) + 1 / (n : ℝ)^c) ≤ sourceAcceptProbability p x)) :
    (∃ q : ANTLocal.RandomIntRAM.Program, sourceAtlanticCity q L) ∧
    (α = 0 → ∃ q : ANTLocal.RandomIntRAM.Program, sourceMonteCarlo q L) := by sorry

end AntStatements.Ch9
