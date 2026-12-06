/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_7

/-!
# Exercise 3.2.2: `(1 + o(1))` characterization and `~ -> Θ`

The source asks for eventually positive `f`, `g : α → ℝ` that `f ~ g` exactly when
`f = (1 + o(1)) g`. The canonical reading of the bracket `1 + o(1)` is a function `ψ` tending to
`0` along the filter, so that `f` agrees eventually with `(1 + ψ) * g`.

The generic-filter lemma `isEquivalent_iff_one_add_isLittleO` below states this characterization
for a `NormedField`, and is reusable by later items about asymptotic equivalence. The labeled
`atTop` form and the other clauses of the exercise live in `Ch3.Exercise_3_2_2`.
-/

open Filter Asymptotics

namespace Asymptotics

public section

/-- The `(1 + o(1))` characterization of asymptotic equivalence: when `v` is eventually nonzero
(here `v x ≠ 0` eventually along `l`, supplied by eventual positivity in the real case), `u ~[l] v`
exactly when `u` agrees eventually with `(1 + ψ) * v` for some `ψ` tending to `0` along `l`. This
is the filter-generic core of Exercise 3.2.2 (1); the eventual-nonzero condition cannot be dropped
(`u = v = 0` forces `0 ~[l] 0` while every `(1 + ψ) * v` vanishes). -/
theorem isEquivalent_iff_one_add_isLittleO {β : Type u} [NormedField β] {l : Filter α}
    {u v : α → β} (hv : ∀ᶠ x in l, v x ≠ 0) :
    u ~[l] v ↔ ∃ ψ : α → β, Tendsto ψ l (nhds 0) ∧ u =ᶠ[l] (fun x ↦ (1 + ψ x) * v x) :=
  sorry

/-- Asymptotic equivalence upgrades to the explicit two-sided big-Theta bound: for eventually
positive `g`, `f ~[atTop] g` gives `Asymptotics.IsThetaWithin atTop f g`, i.e. positive constants
`c`, `d` with `c * g x ≤ f x ≤ d * g x` eventually. -/
theorem IsEquivalent.isThetaWithin_atTop [LinearOrder α] [Nonempty α] {f g : α → ℝ}
    (hg : EventuallyPositive atTop g) (h : f ~[atTop] g) : IsThetaWithin atTop f g :=
  sorry

end

end Asymptotics
