/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_2_Distribution

/-!
# Definition 8.3.2

The distribution `P_X` of a random variable `X` is the function `s ↦ P[X = s]`, owned by
`ProbabilityTheory.rvDist X p` together with its point-mass form `rvDist_apply`. The variable `X`
is uniformly distributed over `S` when `P_X` is the uniform distribution on `S`, owned by the
predicate `ProbabilityTheory.IsUniformlyDistributed`.
-/

open ProbabilityTheory

/-
Definition 8.3.2: the distribution `P_X : S → [0,1]` of a random variable `X : Ω → S` under
`p : PMF Ω` is `P_X s = P[X = s]`, owned as the pushforward `rvDist X p = PMF.map X p` with the
finite point mass `rvDist_apply`, the measure form `rvDist_toMeasure`, and the image support
fact `rvDist_eq_zero_of_notMem_rvImage` (the source's "image of `X` is `S`" read on the codomain).
`X` is uniformly distributed over `S` when `P_X` is the uniform distribution on `S`, owned as
`IsUniformlyDistributed X p` with the pointwise criterion `isUniformlyDistributed_iff`. -/
#check @rvDist
#check @rvDist_apply
#check @rvDist_toMeasure
#check @rvDist_eq_zero_of_notMem_rvImage
#check @IsUniformlyDistributed
#check @isUniformlyDistributed_iff
#check @PMF.uniformOfFintype_apply
