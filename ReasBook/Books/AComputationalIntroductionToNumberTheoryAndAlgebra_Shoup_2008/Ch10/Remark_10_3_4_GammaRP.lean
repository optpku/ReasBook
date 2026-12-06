/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Notation_9_5_1_RPSetup

/-!
# The Algorithm `RP` failure probability `γ(m, k)`

Source (Shoup, §10.3.1): Algorithm `RP` samples `n` uniformly from `{2, …, m}` and returns `n` as
soon as `IsPrime(n)` holds, with `IsPrime(·)` implemented as `MR(·, k)`. Then `γ(m, k)` is the
probability that the output of Algorithm `RP` — with this implementation of `IsPrime` — is
composite. Theorem 10.4 and Remark 10.3.4 both concern the single-round case `k = 1`, and the
explicit table of Remark 10.3.4 records known lower bounds for `-log₂(γ(2^ℓ, 1))`.

This module owns that failure probability as the real-valued probability of the composite-output
event of an explicit `Ch9.RPSetup` run, `gammaRP S = (S.P S.compositeOutput).toReal`, together with
the single-round table `gammaRPTwoPowBound` of Remark 10.3.4. `gammaRP` is deliberately distinct
from `Ch10.probCompositeRPBit`, which is the §10.3.3 quantity `γ′(ℓ, k)`, not the non-primed
`γ(m, k)` of this section.
-/

@[expose] public section

namespace Ch10

universe u

/-- The Algorithm `RP` failure probability `γ` of a concrete run: the probability that Algorithm
`RP` — which samples `n` uniformly from `{2, …, m}` and returns `n` as soon as `IsPrime(n)` holds,
with `IsPrime(·)` implemented as `MR(·, k)` — outputs a composite number. It is computed from the
run's execution measure and composite-output event, so it depends on the actual output
distribution rather than being an unspecified datum. -/
noncomputable def gammaRP {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω) : ℝ :=
  (S.P S.compositeOutput).toReal

/-- `γ(m, k)` is a probability, hence nonnegative. -/
theorem gammaRP_nonneg {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω) : 0 ≤ gammaRP S :=
  sorry

/-- `γ(m, k)` is a probability, hence at most one. -/
theorem gammaRP_le_one {Ω : Type u} [MeasurableSpace Ω] (S : RPSetup Ω) : gammaRP S ≤ 1 :=
  sorry

/-- The explicit table of Remark 10.3.4: known lower bounds for `-log₂(γ(2^ℓ, 1))`, listed as
pairs `(ℓ, v)` with `v ≤ -log₂(γ(2^ℓ, 1))` at `ℓ = 200, 300, 400, 500, 600` and
`v = 3, 19, 37, 55, 74` respectively, exactly as printed in the source. -/
def gammaRPTwoPowBound : List (ℕ × ℕ) :=
  [(200, 3), (300, 19), (400, 37), (500, 55), (600, 74)]

/-- Specification of the table `gammaRPTwoPowBound` by its meaning: a pair `(l, v)` lies in the
table exactly when `l` is one of `200, 300, 400, 500, 600` and `v` is the corresponding tabulated
lower bound `3, 19, 37, 55, 74`. -/
theorem mem_gammaRPTwoPowBound (l v : ℕ) :
    (l, v) ∈ gammaRPTwoPowBound ↔
      (l = 200 ∧ v = 3) ∨ (l = 300 ∧ v = 19) ∨ (l = 400 ∧ v = 37) ∨
        (l = 500 ∧ v = 55) ∨ (l = 600 ∧ v = 74) :=
  sorry

end Ch10
