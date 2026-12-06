/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Notation_8_3_2_Tuple

/-!
# Notation 8.3.2

If `X 1, …, X n` are random variables with `X i : Ω → S i`, then `(X 1, …, X n)` denotes the
random variable mapping `ω` to `(X 1 ω, …, X n ω) : S 1 × ⋯ × S n`. In Lean this is
`ProbabilityTheory.rvFamily X : Ω → ((i : ι) → S i)` with `ι = Fin n`, characterized by
`rvFamily_apply : rvFamily X ω i = X i ω`. The ordered pair `(X 1, X 2)` is `pairFamily
X 1 X 2 : Ω → S 1 × S 2`, characterized by its two coordinate projections
`pairFamily_fst` and `pairFamily_snd`.
-/

open ProbabilityTheory

-- Notation 8.3.2
#check @rvFamily
#check @rvFamily_apply
#check @pairFamily
#check @pairFamily_fst
#check @pairFamily_snd
