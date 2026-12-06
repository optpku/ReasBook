/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceLanguageRecognition

@[expose] public section
namespace AntStatements.Ch9

theorem lasVegasStrictImpliesDeterministicPolynomial {L : BitLanguage}
    {p : ANTLocal.RandomIntRAM.Program} (hLV : sourceLasVegas p L)
    (htime : sourceStrictBooleanTime p) : sourceDeterministicLanguage L := by sorry

end AntStatements.Ch9
