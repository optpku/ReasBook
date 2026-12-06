/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_10_BaseCost

/-!
# Remark 3.7.10: the base `B` and the implied big-O constants

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 81.




The source gives no numeric formula for the implied constant as a function of `B`. The reusable
owner of a base-indexed constant is `Ch3.IsBigOWithBaseConstant` in
`Ch3/Remark_3_7_10_BaseCost.lean`; the source-facing bridge below erases that constant, recovering
the base-free `f =O[l] g` in which the base of Theorem 3.3 does not appear.
-/

open Filter Asymptotics

public section

namespace Ch3

/-- Remark 3.7.10: a base-indexed explicit-constant estimate, whose implied constant is read at
the chosen base `B` from a family `c : ℕ → ℝ`, entails the base-free `f =O[l] g` of Theorem 3.3.
The conclusion mentions neither `B` nor the constant, so base changes can affect only the hidden
constant, not the displayed asymptotic statement. No numeric dependence of the constant on `B` is
asserted, since the source supplies none. -/
theorem remark_3_7_10_impliedConstant_erases
    {α : Type u} {β : Type v} [Norm β] {B : ℕ} {l : Filter α} {f g : α → β}
    (h : IsBigOWithBaseConstant B l f g) : f =O[l] g :=
  sorry

end Ch3

end
