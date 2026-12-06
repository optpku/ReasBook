/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_6
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Exercise 3.2.1: little-o versus big-O and transitivity of the Landau relations

The source (printed as EXERCISE 3.1) asks, for real-valued functions of `x → ∞`, to show

(a) `f = o(g)` implies `f = O(g)` and `g ≠ O(f)`;
(b) `f = O(g)` and `g = O(h)` imply `f = O(h)`;
(c) `f = O(g)` and `g = o(h)` imply `f = o(h)`;
(d) `f = o(g)` and `g = O(h)` imply `f = o(h)`.

The canonical owners are mathlib's `Asymptotics.IsBigO` and `Asymptotics.IsLittleO` at the filter
`atTop`, written `=O[atTop]` and `=o[atTop]`. The chapter's standing eventual-positivity setup
`EventuallyPositive atTop` from `Ch3.Definition_3_2_1_Eventually` is carried as an explicit
hypothesis of clauses (a,1) and (a,2); in (a,2) it supplies the nonvanishing of `g` that makes the
negative conclusion `¬ g =O[atTop] f` valid. Its nonvanishing companion
`isLittleO_not_isBigO_of_eventuallyNe` records the minimal hypothesis actually used. Clauses (b)–(d)
need no such hypothesis and are stated as bare implications.

Clause (a) is split into its two independently reusable conclusions: `o → O` and, under the
source hypotheses, `g` is not big-O of `f`. Clauses (b)–(d) are the source-facing instances of the
transitivity API `IsBigO.trans`, `IsBigO.trans_isLittleO`, and `IsLittleO.trans_isBigO`.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- Exercise 3.2.1 (a,1): the source's `f = o(g)` implies `f = O(g)`, for `f, g : α → ℝ` under the
chapter's eventually-positive setup for `f` and `g` as `x → ∞`. -/
theorem isLittleO_isBigO [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hfg : f =o[atTop] g) : f =O[atTop] g :=
  sorry

/-- Exercise 3.2.1 (a,2): the source's `f = o(g)` implies `g ≠ O(f)`, for eventually positive
`f, g : α → ℝ` as `x → ∞`. The eventual positivity of `f` is needed because `O(f)` is only
meaningful asymptotically when `f` is eventually positive. -/
theorem isLittleO_not_isBigO_of_eventuallyPositive [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hg : EventuallyPositive atTop g)
    (hfg : f =o[atTop] g) : ¬ g =O[atTop] f :=
  sorry

/-- Exercise 3.2.1 (a,2), nonvanishing form: if `f =o[atTop] g` and `g` is eventually nonzero,
then `g` is not big-O of `f`. This isolates the exact reason the negative conclusion in (a,2)
holds, without requiring eventual positivity of `f`. -/
theorem isLittleO_not_isBigO_of_eventuallyNe [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hne : ∀ᶠ x in atTop, g x ≠ 0) (hfg : f =o[atTop] g) : ¬ g =O[atTop] f :=
  sorry

/-- Exercise 3.2.1 (b): transitivity of big-O at `x → ∞`. If `f =O[atTop] g` and
`g =O[atTop] h`, then `f =O[atTop] h`. -/
theorem isBigO_trans [LinearOrder α] [Nonempty α] (f g h : α → ℝ) :
    (f =O[atTop] g ∧ g =O[atTop] h) → f =O[atTop] h :=
  sorry

/-- Exercise 3.2.1 (c): big-O followed by little-o is little-o. If `f =O[atTop] g` and
`g =o[atTop] h`, then `f =o[atTop] h`. -/
theorem isBigO_trans_isLittleO [LinearOrder α] [Nonempty α] (f g h : α → ℝ) :
    (f =O[atTop] g ∧ g =o[atTop] h) → f =o[atTop] h :=
  sorry

/-- Exercise 3.2.1 (d): little-o followed by big-O is little-o. If `f =o[atTop] g` and
`g =O[atTop] h`, then `f =o[atTop] h`. -/
theorem isLittleO_trans_isBigO [LinearOrder α] [Nonempty α] (f g h : α → ℝ) :
    (f =o[atTop] g ∧ g =O[atTop] h) → f =o[atTop] h :=
  sorry

end

end Asymptotics
