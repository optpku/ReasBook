/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceGenerateTest
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRNSampling

@[expose] public section
noncomputable section
namespace AntStatements.Ch9
open GenerateTest
local instance (m : ℕ) : MeasurableSpace (Trial (Fin (2 ^ sourceRNWidth m))) := ⊤

/-- RN is generate-and-test with a fresh uniform ell-bit candidate and the
deterministic test y<m. The candidate and test costs include actual bit length
and a fixed comparison overhead. -/
def rnGenerateTrial (m : ℕ) : PMF (Trial (Fin (2 ^ sourceRNWidth m))) :=
  trialLaw
    ((PMF.uniformOfFintype (Fin (2 ^ sourceRNWidth m))).map
      (fun y => some (y, sourceRNWidth m)))
    (fun y => PMF.pure (some (decide (y.val < m), 1))) 0

theorem rnGenerateTrial_acceptance (m : ℕ) (hm : 0 < m) :
    (rnGenerateTrial m).toMeasure {t | ∃ y, acceptedOutput t = some y} =
      (m : ENNReal) / 2 ^ sourceRNWidth m := by sorry

end AntStatements.Ch9
