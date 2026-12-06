/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_3

/-!
# Definition 3.2.4: big-Omega notation

The source writes `f = Ω(g)` when `f x ≥ c * g x` for some positive constant `c` and all
sufficiently large `x`, under the chapter's standing hypotheses that `f` and `g` are defined
eventually and that `g` is eventually positive.

The canonical owner is the existing project relation `Asymptotics.IsBigOmega` from
`Ch3.Definition_3_2_2`, whose tail bridge is `Asymptotics.isBigOmega_atTop_iff_tail`. This item
records that bridge with the standing hypotheses of the preceding definitions carried along,
mirroring `Asymptotics.isBigO_atTop_iff_tail_def` from `Ch3.Definition_3_2_3`.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- Definition 3.2.4: under the standing hypotheses that `f` and `g` are eventually defined and
`g` is eventually positive, `f = Ω(g)`, i.e. `IsBigOmega atTop f g`, holds exactly when
`f x ≥ c * g x` for some positive constant `c` and all `x ≥ x₀`. -/
theorem isBigOmega_atTop_iff_tail_def [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hf : EventuallyDefined atTop f) (hgdef : EventuallyDefined atTop g)
    (hg : EventuallyPositive atTop g) :
    IsBigOmega atTop f g ↔ ∃ c, 0 < c ∧ ∃ x₀, ∀ x, x₀ ≤ x → c * g x ≤ f x :=
  sorry

end

end Asymptotics
