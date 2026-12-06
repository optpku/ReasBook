/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2

/-!
# Definition 3.2.3: big-O notation

The source writes `f = O(g)` when `|f x| ≤ c * g x` for some positive constant `c` and all
sufficiently large `x`. The canonical owner of big-O is mathlib's `Asymptotics.IsBigO`
(`f =O[atTop] g`), and the tail bridge for the `x ≥ x₀` reading already lives in
`Ch3.Definition_3_2_2` as `Asymptotics.isBigO_atTop_iff_tail`.

This item records the `O` clause with the standing hypotheses of the preceding definitions:
`f` and `g` are eventually defined and `g` is eventually positive. The eventual-definedness
hypotheses are carried for source fidelity; mathlib's `IsBigO` statement does not need them.
-/

open Filter

namespace Asymptotics

public section

/-- Definition 3.2.3: under the standing hypotheses that `f` and `g` are eventually defined and
`g` is eventually positive, `f = O(g)`, i.e. the canonical `f =O[atTop] g`, holds exactly when
`|f x| ≤ c * g x` for some positive constant `c` and all `x ≥ x₀`. This is the source's big-O
clause; the underlying tail bridge is `isBigO_atTop_iff_tail`. -/
theorem isBigO_atTop_iff_tail_def [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hf : EventuallyDefined atTop f) (hgdef : EventuallyDefined atTop g)
    (hg : EventuallyPositive atTop g) :
    f =O[atTop] g ↔ ∃ c, 0 < c ∧ ∃ x₀, ∀ x, x₀ ≤ x → |f x| ≤ c * g x :=
  sorry

end

end Asymptotics
