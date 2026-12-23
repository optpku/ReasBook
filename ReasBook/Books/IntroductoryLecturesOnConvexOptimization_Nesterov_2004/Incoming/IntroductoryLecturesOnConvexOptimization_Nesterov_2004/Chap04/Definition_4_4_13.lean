/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_2_3
import ReasLib.Optimization.Algorithms.TrustRegion.LocalModel

universe u

/-
Source-facing Lean notation for the textbook local-model decrease quantity `Δ_r(x)` after
supplying the required finiteness proof for the canonical closed-ball partial infimum.
-/
namespace LocalModelNotation

scoped notation:max "Δ[" f:arg "; " ψ:arg "; " r:arg "](" x:arg "; " hx:arg ")" =>
  localModelDecreaseAt f ψ r x hx

end LocalModelNotation

open scoped ConvexAnalysis LocalModelNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_4_13.lean
Definition 4.4.13. The local-model decrease `Δ_r(x) = f x - inf_{y ∈ B̄(x,r)} ψ(x;y)`
is defined on the centers where the extended-real infimum over the closed trust-region ball
is finite. The ball gives the feasible fiber of the constrained partial infimum. A real lower
bound on the model values suffices for finiteness because the ball contains its center.
-/
#check (_root_.localModelDecrease : ∀ {E₁ : Type u} [PseudoMetricSpace E₁]
    (_f : E₁ → ℝ) (ψ : E₁ → E₁ → ℝ) (r : NNReal),
    localModelFiniteDomain ψ r → ℝ)

#check (_root_.localModelFiniteDomain : ∀ {E₁ : Type u} [PseudoMetricSpace E₁],
    (E₁ → E₁ → ℝ) → NNReal → Set E₁)

#check (_root_.mem_localModelFiniteDomain_of_bddBelow : ∀ {E₁ : Type u} [PseudoMetricSpace E₁]
    (ψ : E₁ → E₁ → ℝ) (r : NNReal) (x : E₁),
    BddBelow (ψ x '' Metric.closedBall x r) → x ∈ localModelFiniteDomain ψ r)

#check (_root_.bddBelow_image_closedBall_of_nonneg : ∀ {E₁ : Type u} [PseudoMetricSpace E₁]
    (ψ : E₁ → E₁ → ℝ) (r : NNReal),
    (∀ x y, 0 ≤ ψ x y) → ∀ x : E₁, BddBelow (ψ x '' Metric.closedBall x r))

#check (_root_.localModelDecreaseAt : ∀ {E₁ : Type u} [PseudoMetricSpace E₁]
    (_f : E₁ → ℝ) (ψ : E₁ → E₁ → ℝ) (r : NNReal) (x : E₁),
    x ∈ localModelFiniteDomain ψ r → ℝ)

#check (_root_.localModelDecreaseAt_eq_sub_sInf : ∀ {E₁ : Type u} [PseudoMetricSpace E₁]
    (f : E₁ → ℝ) (ψ : E₁ → E₁ → ℝ) (r : NNReal) (x : E₁)
    (hx : x ∈ localModelFiniteDomain ψ r),
    Δ[f; ψ; r](x; hx) = f x - sInf (ψ x '' Metric.closedBall x r))

#check (_root_.localModelDecreaseAt_eq_sub_sInf_of_bddBelow :
    ∀ {E₁ : Type u} [PseudoMetricSpace E₁]
    (f : E₁ → ℝ) (ψ : E₁ → E₁ → ℝ) (r : NNReal) (x : E₁)
    (hψ : BddBelow (ψ x '' Metric.closedBall x r)),
    Δ[f; ψ; r](x; (mem_localModelFiniteDomain_of_bddBelow ψ r x hψ)) =
      f x - sInf (ψ x '' Metric.closedBall x r))
