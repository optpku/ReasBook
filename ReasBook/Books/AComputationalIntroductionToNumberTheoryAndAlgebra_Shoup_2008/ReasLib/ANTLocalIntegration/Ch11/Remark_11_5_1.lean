/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Algorithm_11_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_5_1

/-!
# Remark 11.5.1 (§11.2.5)

Source (Shoup, §11.2.5 *A space-efficient square-root time algorithm*): "We present a more
space-efficient alternative to the algorithm in §11.2.2, the analysis of which we leave as a
series of exercises for the reader."

The source prints this passage without a visible `11.5.1` token; the supplied label is preserved
verbatim per the statement contract. The §11.2.2 algorithm (baby step/giant step) stores about
`q^(1/2)` elements of `Z_p`, while the algorithm of §11.2.5 stores only a constant number of
elements of `Z_p`. That comparison is the contextual prose of §11.2.2 and is not stated here as a
cost theorem; instead this file records the remark by anchoring it to the existing §11.2.5 owners:
the algorithm `DiscreteLog.algorithm_11_5_1` is exactly the initialised three-field state
`DiscreteLog.State` built by `DiscreteLog.State.init`, whose three stored components are the two
pairs `main`, `ahead` and the counter `i`. The deferral of the analysis to exercises introduces no
theorem.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Remark 11.5.1: the "more space-efficient alternative" algorithm of §11.2.5, as initialised
by `algorithm_11_5_1`, is the constant-size run state `State.init` built from the step function
`H = stepFunction (Subgroup.zpowers γ) (Subgroup.mem_zpowers γ) α F` of Definition 11.5.1
and the digit map `F`. Thus its storage is the three observable fields `main`, `ahead`, and
`i`, and not a table of about `q^(1/2)` stored elements as in §11.2.2. -/
theorem remark_11_5_1_state (p q : ℕ) [Fact p.Prime] (hq : q.Prime) (hqdiv : q ∣ p - 1)
    (γ : (ZMod p)ˣ) (horder : orderOf γ = q) (α : Subgroup.zpowers γ)
    (F : Subgroup.zpowers γ → Fin q) :
    algorithm_11_5_1 p q hq hqdiv γ horder α F =
      State.init q hq (stepFunction (Subgroup.zpowers γ) (Subgroup.mem_zpowers γ) α F) F α :=
  sorry

/- Remark 11.5.1 provenance anchors: the §11.2.5 algorithm and its step function, the concrete
constant-size state with its three stored components, and the initialisation companions exposing
those components. -/
#check @DiscreteLog.algorithm_11_5_1
#check @DiscreteLog.stepFunction
#check @DiscreteLog.State
#check @DiscreteLog.State.init
#check @DiscreteLog.State.main
#check @DiscreteLog.State.ahead
#check @DiscreteLog.State.i
#check @DiscreteLog.State.init_main
#check @DiscreteLog.State.init_ahead
#check @DiscreteLog.State.init_i

end DiscreteLog
