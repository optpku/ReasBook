/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Notation_9_3_5_UniformSampler

/-! The assignment y ← T is executed using an available algorithm whose actual
output law is uniform on the finite nonempty set T. -/

#check @UniformSampler.ofFinset
#check @UniformSampler.hasLaw_toPMF
