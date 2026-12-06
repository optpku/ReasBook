/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceLanguageRecognition

@[expose] public section
namespace AntStatements.Ch9

theorem lasVegas_iff_monteCarlo_and_compl (L : BitLanguage) :
    (∃ p : ANTLocal.RandomIntRAM.Program, sourceLasVegas p L) ↔
      (∃ p : ANTLocal.RandomIntRAM.Program, sourceMonteCarlo p L) ∧
      (∃ q : ANTLocal.RandomIntRAM.Program, sourceMonteCarlo q Lᶜ) := by sorry

end AntStatements.Ch9
