/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Definition 3.2.6: little-o and asymptotic equivalence

The source writes `f = o(g)` when `f x / g x → 0` as `x → ∞`, read "`f` is little-o of `g`", and
`f ∼ g` when `f x / g x → 1`, read "`f` is asymptotically equal to `g`". Both clauses are
recorded here. The canonical owners are mathlib's `Asymptotics.IsLittleO`
(notation `f =o[atTop] g`) and `Asymptotics.IsEquivalent` (notation `f ~[atTop] g`).

The source only requires `f` and `g` to be defined for all sufficiently large `x`, and assumes
that `g` is eventually positive; this positivity is what makes the ratio `f x / g x` meaningful
on a tail. The little-o clause is formalized below as the atTop ratio bridge for
`Asymptotics.IsLittleO`. The asymptotic-equality clause is owned by
`Asymptotics.isEquivalent_atTop_iff_tendsto_div` in `Ch3/Definition_3_2_7.lean`; it is not
duplicated here to keep a single label-associated entry and to avoid a reverse import.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- Definition 3.2.6: under the source's standing hypotheses that `f` and `g` are eventually
defined and `g` is eventually positive, the source's `f = o(g)` — the canonical
`f =o[atTop] g` — holds exactly when `f x / g x → 0` as `x → ∞`. -/
theorem isLittleO_atTop_iff_tendsto_div [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hf : EventuallyDefined atTop f) (hgdef : EventuallyDefined atTop g)
    (hg : EventuallyPositive atTop g) :
    f =o[atTop] g ↔ Filter.Tendsto (fun x ↦ f x / g x) atTop (nhds 0) :=
  sorry

/-- Definition 3.2.6: elimination direction of the little-o ratio reading: `f =o[atTop] g`
yields `f x / g x → 0` as `x → ∞`. -/
theorem isLittleO_atTop_tendsto_div [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hf : EventuallyDefined atTop f) (hgdef : EventuallyDefined atTop g)
    (hg : EventuallyPositive atTop g) (h : f =o[atTop] g) :
    Filter.Tendsto (fun x ↦ f x / g x) atTop (nhds 0) :=
  sorry

/-- Definition 3.2.6: introduction direction of the little-o ratio reading: `f x / g x → 0`
as `x → ∞` yields `f =o[atTop] g`. -/
theorem isLittleO_atTop_of_tendsto_div [LinearOrder α] [Nonempty α] (f g : α → ℝ)
    (hf : EventuallyDefined atTop f) (hgdef : EventuallyDefined atTop g)
    (hg : EventuallyPositive atTop g)
    (h : Filter.Tendsto (fun x ↦ f x / g x) atTop (nhds 0)) :
    f =o[atTop] g :=
  sorry

/- The second clause of the source, `f ∼ g` iff `f x / g x → 1`, is formalized in
`Ch3/Definition_3_2_7.lean` as `Asymptotics.isEquivalent_atTop_iff_tendsto_div`. -/

#check Asymptotics.IsLittleO
#check @Asymptotics.isLittleO_iff_tendsto'
#check @Asymptotics.IsLittleO.tendsto_div_nhds_zero
#check Asymptotics.IsEquivalent
#check @Asymptotics.isEquivalent_iff_tendsto_one
#check (fun x : ℝ ↦ x ^ 2) =o[atTop] (fun x : ℝ ↦ x ^ 3)

end

end Asymptotics
