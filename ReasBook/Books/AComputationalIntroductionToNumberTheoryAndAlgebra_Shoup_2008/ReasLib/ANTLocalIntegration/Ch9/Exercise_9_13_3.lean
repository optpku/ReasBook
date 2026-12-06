/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceLanguageRecognition

@[expose] public section
open scoped ENNReal
namespace AntStatements.Ch9

theorem monteCarloRecognizedWithStrictPolyTimeErrorBound {L : BitLanguage}
    {p : ANTLocal.RandomIntRAM.Program} (h : sourceMonteCarlo p L) :
    ∃ q : ANTLocal.RandomIntRAM.Program,
      sourceMonteCarlo q L ∧ sourceStrictBooleanTime q ∧
      ∀ x : BitString, sourceLanguageError q L x ≤ (2 : ℝ≥0∞)^(-(x.length : ℤ)) := by sorry

end AntStatements.Ch9
