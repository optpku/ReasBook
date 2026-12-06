/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_7_1

/-! The printed remark is historical. Its mathematical objects are the two
distributions on squares and nonsquares in the Jacobi kernel from §12.6. -/
@[expose] public section
namespace ANTLocal.Ch12.SourceMetadata

def quadratic_residuosity_attribution : String × String :=
  ("quadratic residuosity assumption", "Goldwasser and Micali [41]")

#check ANTLocal.RootReductions.SquareUnits
#check ANTLocal.RootReductions.NonsquareJacobiUnits
#check ANTLocal.RootReductions.distinguishingGap

end ANTLocal.Ch12.SourceMetadata
