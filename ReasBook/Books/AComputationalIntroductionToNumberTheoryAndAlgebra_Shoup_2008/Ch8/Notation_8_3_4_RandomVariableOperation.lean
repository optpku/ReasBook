/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Notation_8_3_3_ApplyRV
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Binary operations on random variables

For a binary operation `op : S → S → S` on a fixed value set `S` and random variables
`X Y : Ω → S`, the source's `X ⋆ Y` denotes the pointwise random variable
`ω ↦ op (X ω) (Y ω)`. This is the binary special case of the general function notation
`applyRV`, obtained by reading the pair `(X ω, Y ω)` as the two entries of a `Fin 2` tuple.
The operation is an explicit function argument, never a typeclass, because the source's `⋆`
is whatever notation a particular operation already carries (e.g. `+` or `*`).
-/

@[expose] public section

open ProbabilityTheory

namespace ProbabilityTheory

universe uΩ uS

/-- `applyRVOp op X Y` is the random variable `ω ↦ op (X ω) (Y ω)`, the pointwise binary
operation of `X` and `Y` taking values in `S`. -/
def applyRVOp {Ω : Type uΩ} {S : Type uS} (op : S → S → S) (X Y : Ω → S) : Ω → S :=
  fun ω ↦ op (X ω) (Y ω)

/-- Defining equation of `applyRVOp`: `applyRVOp op X Y ω = op (X ω) (Y ω)`. -/
theorem applyRVOp_def {Ω : Type uΩ} {S : Type uS} (op : S → S → S) (X Y : Ω → S) (ω : Ω) :
    applyRVOp op X Y ω = op (X ω) (Y ω) := sorry

/-- The binary operation random variable is the `Fin 2` special case of the general function
notation: `X ⋆ Y` equals `applyRV` applied to `op` read as a function of the tuple `(X, Y)`
indexed by `Fin 2`. -/
theorem applyRVOp_eq_applyRV {Ω : Type uΩ} {S : Type uS} (op : S → S → S) (X Y : Ω → S) :
    applyRVOp op X Y
      = applyRV (fun q : Fin 2 → S ↦ op (q 0) (q 1))
          (fun i : Fin 2 ↦ if i = 0 then X else Y) := sorry

/-- Law-level bridge: the distribution of `X ⋆ Y` under `p` is the pushforward, under the
operation read on pairs of the value set, of the joint distribution of `(X, Y)`. -/
theorem applyRVOp_map {Ω S : Type uΩ} (op : S → S → S) (X Y : Ω → S) (p : PMF Ω) :
    rvDist (applyRVOp op X Y) p
      = (rvDist (pairFamily X Y) p).map (fun q : S × S ↦ op q.1 q.2) := sorry

/-- Finite-sample point-mass form of the law bridge: on a finite sample space, the mass of
`X ⋆ Y` at `s` is the `p`-sum of the sample points `ω` with `op (X ω) (Y ω) = s`. -/
theorem applyRVOp_rvDist_apply {Ω S : Type uΩ} [Fintype Ω] [DecidableEq S] (op : S → S → S)
    (X Y : Ω → S) (p : PMF Ω) (s : S) :
    rvDist (applyRVOp op X Y) p s = ∑ ω : Ω, if s = op (X ω) (Y ω) then p ω else 0 := sorry

end ProbabilityTheory
