/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_4_1_LocalResidues

/-!
# Remark 11.7.5

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 358.




See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 358.


-/

@[expose] public section

universe u

namespace DiscreteLog

/- Remark 11.7.5: the algorithms of §11.2.4 are Pohlig–Hellman variants; only the local-residue
reduction API is reused, nothing about recursion trees is asserted. -/
#check @isCRTReduction_localLogFamily
#check @localLogFamily
#check @isCRTReduction

end DiscreteLog
