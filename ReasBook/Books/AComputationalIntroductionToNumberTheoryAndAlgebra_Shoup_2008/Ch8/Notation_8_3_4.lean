/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Notation_8_3_4_RandomVariableOperation

/-!
# Notation 8.3.4

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 239.






-/

@[expose] public section

open ProbabilityTheory

/-- Notation 8.3.4: `X ⋆ Y` is the random variable `ω ↦ op (X ω) (Y ω)`, namely
`applyRVOp op X Y`. -/
example {Ω S : Type} (op : S → S → S) (X Y : Ω → S) :
    applyRVOp op X Y = fun ω ↦ op (X ω) (Y ω) := rfl

-- Companion API of the binary random-variable operation.
#check @applyRVOp
#check @applyRVOp_def
#check @applyRVOp_eq_applyRV
#check @applyRVOp_map
#check @applyRVOp_rvDist_apply
