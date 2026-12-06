/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2

/-!
# Notation 2.12.1: the asymptotic-notation roster

The source paragraph is the opening roadmap of the chapter *Computing with large integers*: "In
this chapter, we review standard asymptotic notation, introduce the formal computational model that
we shall use throughout the rest of the text, and discuss basic algorithms for computing with large
integers." It is a chapter plan, not a mathematical definition: it fixes no object, no formula, and
no data payload of its own.

The only formalizable content it names is the standard asymptotic-notation roster. For functions of
a real variable, with `g` standing for the eventual positivity hypothesis that the comparison
function is positive for all sufficiently large arguments, the roster consists of the relations
`f = O(g)`, `f = Ω(g)`, `f = Θ(g)`, `f = o(g)`, and `f ∼ g`. The relations `O`, `Θ`, `o`, and `∼`
are the mathlib declarations `Asymptotics.IsBigO`, `Asymptotics.IsTheta`,
`Asymptotics.IsLittleO`, and `Asymptotics.IsEquivalent`; the relation `Ω` and the explicit
two-sided `Θ` bound are the repository declarations `Asymptotics.IsBigOmega` and
`Asymptotics.IsThetaWithin`; the standing hypothesis is `Asymptotics.EventuallyPositive`. Every
entry is applied at the filter `atTop`, modelling `x → ∞`.

This item is therefore a pure canonical-reuse record: the source-facing mapping is captured by the
labeled `#check` block below rather than by a redundant new declaration.
-/

open Filter Asymptotics

open scoped Asymptotics

public section

/- Notation 2.12.1: standard asymptotic notation. The chapter roadmap names the standard asymptotic
relations, all of which are already owned by the repository. `Asymptotics.IsBigO`,
`Asymptotics.IsTheta`, `Asymptotics.IsLittleO`, and `Asymptotics.IsEquivalent` are the mathlib
declarations for `O`, `Θ`, `o`, and `∼`; `Asymptotics.IsBigOmega` and `Asymptotics.IsThetaWithin`
are the repository declarations for `Ω` and the explicit two-sided `Θ` bound, and
`Asymptotics.EventuallyPositive` is the standing hypothesis that the comparison function is
eventually positive. These are listed here rather than restated as new declarations. Each entry is
applied at the filter `atTop`. -/

#check (fun x : ℝ ↦ x) =O[atTop] (fun y : ℝ ↦ y)
#check (fun x : ℝ ↦ x) =Θ[atTop] (fun y : ℝ ↦ y)
#check (fun x : ℝ ↦ x) =o[atTop] (fun y : ℝ ↦ y)
#check (fun x : ℝ ↦ x) ~[atTop] (fun y : ℝ ↦ y)
#check Asymptotics.IsBigOmega atTop (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)
#check Asymptotics.IsThetaWithin atTop (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)
#check Asymptotics.EventuallyPositive atTop (fun x : ℝ ↦ x)

#check @Asymptotics.IsBigO
#check @Asymptotics.IsTheta
#check @Asymptotics.IsLittleO
#check @Asymptotics.IsEquivalent
#check Asymptotics.IsBigOmega
#check Asymptotics.IsThetaWithin
#check Asymptotics.EventuallyPositive

end
