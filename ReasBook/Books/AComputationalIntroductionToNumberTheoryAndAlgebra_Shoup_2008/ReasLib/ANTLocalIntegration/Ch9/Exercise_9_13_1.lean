/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceLanguageRecognition

@[expose] public section
namespace AntStatements.Ch9

theorem monteCarloOfLasVegas {L : BitLanguage} {p : ANTLocal.RandomIntRAM.Program}
    (h : sourceLasVegas p L) :
    ∃ q : ANTLocal.RandomIntRAM.Program, sourceMonteCarlo q L := by sorry

theorem atlanticCityOfMonteCarlo {L : BitLanguage} {p : ANTLocal.RandomIntRAM.Program}
    (h : sourceMonteCarlo p L) :
    ∃ q : ANTLocal.RandomIntRAM.Program, sourceAtlanticCity q L := by sorry

end AntStatements.Ch9
