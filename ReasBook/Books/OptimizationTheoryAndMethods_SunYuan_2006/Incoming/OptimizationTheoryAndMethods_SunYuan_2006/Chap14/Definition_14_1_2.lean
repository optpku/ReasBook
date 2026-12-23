/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Normed.Operator.NNNorm
import SunYuanOptimizationTheoryMethods.Chapter14.LocallyLipschitzAt
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_1_extra_1
import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative
import ReasLib.Analysis.Calculus.ClarkeDifferential

open Filter
open scoped ClarkeDirectionalDerivative ClarkeDifferential

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/Definition_14_1_2.lean
Chapter14 Definition 14.1.2 (1): If `f` is Lipschitz near `x`, the generalized differential
(Clarke differential) at `x` consists of the continuous linear functionals whose values
in every direction are dominated by the Clarke directional derivative. An element of
`(∂ᶜ f) x` is a generalized gradient at `x`. The extended-real inequality also defines
the set without a local Lipschitz hypothesis. -/
#check (_root_.clarkeDifferential : (E → ℝ) → E → Set (StrongDual ℝ E))

#check (_root_.mem_clarkeDifferential_iff :
  ∀ (f : E → ℝ) (x : E) (ξ : StrongDual ℝ E),
    ξ ∈ (∂ᶜ f) x ↔ ∀ d : E, (ξ d : EReal) ≤ fᵒ(x; d))

#check (_root_.clarkeDirectionalDeriv : (E → ℝ) → E → E → EReal)

#check (_root_.clarkeDirectionalDeriv_eq_limsup :
  ∀ (f : E → ℝ) (x d : E),
    fᵒ(x; d) = Filter.limsup
      (fun p : E × ℝ ↦ (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal))
      (nhdsWithin (x, (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Set.univ d)))

#check (_root_.wholeSpaceClarkePairFilter_neBot :
  ∀ (x d : E),
    (nhdsWithin (x, (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Set.univ d)).NeBot)

#check (_root_.eventuallyMemClosedBallEndpoints_of_closedBallLipschitz :
  ∀ (x d : E) {ε : ℝ}, 0 < ε →
    ∀ᶠ p in nhdsWithin (x, (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Set.univ d),
      p.1 ∈ Metric.closedBall x ε ∧ p.1 + p.2 • d ∈ Metric.closedBall x ε)

#check (_root_.eventuallyAbsClarkeQuotient_le_of_closedBallLipschitz :
  ∀ (f : E → ℝ) (x d : E) (K : NNReal) {ε : ℝ}, 0 < ε →
    LipschitzOnWith K f (Metric.closedBall x ε) →
      ∀ᶠ p in nhdsWithin (x, (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Set.univ d),
        |(f (p.1 + p.2 • d) - f p.1) / p.2| ≤ (K : ℝ) * ‖d‖)

#check (_root_.clarkeDirectionalDeriv_bounds_of_closedBallLipschitz :
  ∀ (f : E → ℝ) (x d : E) (K : NNReal),
    (∃ ε : ℝ, 0 < ε ∧ LipschitzOnWith K f (Metric.closedBall x ε)) →
      ((-((K : ℝ) * ‖d‖) : ℝ) : EReal) ≤ fᵒ(x; d) ∧
        fᵒ(x; d) ≤ (((K : ℝ) * ‖d‖ : ℝ) : EReal))

#check (_root_.clarkeDirectionalDeriv_ne_top_ne_bot_of_locallyLipschitzAt :
  ∀ (f : E → ℝ) (x d : E), LocallyLipschitzAt f x → fᵒ(x; d) ≠ ⊤ ∧ fᵒ(x; d) ≠ ⊥)

#check (_root_.clarkeDirectionalDerivReal : (E → ℝ) → E → E → ℝ)

#check (_root_.coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt :
  ∀ (f : E → ℝ) (x d : E), LocallyLipschitzAt f x →
    (clarkeDirectionalDerivReal f x d : EReal) = fᵒ(x; d))

/- Chapter14 Definition 14.1.2 (2): For `ξ : StrongDual ℝ E`, the operator norm `‖ξ‖`
is the supremum of the norms of its values on the closed unit ball. -/
#check (_root_.ContinuousLinearMap.sSup_unitClosedBall_eq_norm :
  ∀ ξ : StrongDual ℝ E, sSup ((fun y : E ↦ ‖ξ y‖) '' Metric.closedBall (0 : E) 1) = ‖ξ‖)
