/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_4
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_5_2
import ReasLib.Optimization.Problems.BlackBox.Smooth

open scoped Gradient

universe u

namespace GStarNotation

scoped notation:max "𝒢⋆[" L:arg "]" => setOf (fun f ↦ _root_.ReasLib.IsBoundedBelowSmooth f L)

end GStarNotation

open scoped GStarNotation

/- Definition 1.6.5 (1): an objective `f : E → ℝ` belongs to the textbook class `𝒢_*` when
it is `C^{1,1}_L` and bounded below. Specializing the real Hilbert space `E` to `ℝⁿ`
recovers the textbook formulation. -/
#check (@_root_.ReasLib.IsBoundedBelowSmooth :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → NNReal → Prop)

#check (@_root_.ReasLib.isBoundedBelowSmooth_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L : NNReal),
    f ∈ 𝒢⋆[L] ↔ ContDiff ℝ 1 f ∧ LipschitzWith L (∇ f) ∧ BddBelow (Set.range f))

#check (@_root_.ReasLib.IsBoundedBelowSmooth.contDiff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : NNReal}, f ∈ 𝒢⋆[L] → ContDiff ℝ 1 f)

#check (@_root_.ReasLib.IsBoundedBelowSmooth.lipschitz_gradient :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : NNReal}, f ∈ 𝒢⋆[L] → LipschitzWith L (∇ f))

#check (@_root_.ReasLib.IsBoundedBelowSmooth.bddBelow :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : NNReal}, f ∈ 𝒢⋆[L] → BddBelow (Set.range f))

#check (@_root_.ReasLib.IsBoundedBelowSmooth.differentiableAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : NNReal}, f ∈ 𝒢⋆[L] → ∀ x : E, DifferentiableAt ℝ f x)

#check (@_root_.ReasLib.IsBoundedBelowSmooth.hasGradientAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L : NNReal}, f ∈ 𝒢⋆[L] → ∀ x : E, HasGradientAt f (∇ f x) x)

/- An ε-solution `x̄` for `f` relative to `x₀` satisfies `f(x̄) ≤ f(x₀)` and
`‖∇ f(x̄)‖ ≤ ε`. The predicate is defined on plain objectives using the totalized gradient.
For members of `𝒢⋆[L]`, differentiability ensures this is the genuine gradient.
Specializing to `ℝⁿ` gives the textbook stopping test. -/
#check (@_root_.ReasLib.IsEpsilonSolution :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → ℝ → E → Prop)

#check (@_root_.ReasLib.isEpsilonSolution_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x0 xBar : E) (ε : ℝ),
    _root_.ReasLib.IsEpsilonSolution f x0 ε xBar ↔ f xBar ≤ f x0 ∧ ‖∇ f xBar‖ ≤ ε)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_6_5.lean
Definition 1.6.5 (2): the textbook class `𝒢_*` at accuracy threshold `ε` is the
black-box optimization problem class whose model consists of lower-bounded unconstrained
`C^{1,1}_L(ℝⁿ)` objectives. Its first-order oracle returns `(f x, ∇ f x)` at a query
`x`. The stopping criterion accepts exactly the triples `(f, x₀, x̄)` for which `x̄`
is an ε-solution for the model objective `f` relative to `x₀`. -/
#check (_root_.BlackBoxOptimizationProblemClass.smoothUnconstrained :
  ∀ (n : ℕ) (L : NNReal), ℝ → BlackBoxOptimizationProblemClass
    (EuclideanSpace ℝ (Fin n))
    (ℝ × EuclideanSpace ℝ (Fin n))
    ({ f : EuclideanSpace ℝ (Fin n) → ℝ // f ∈ 𝒢⋆[L] } ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))

#check (@_root_.BlackBoxOptimizationProblemClass.smoothUnconstrained_stops_iff :
  ∀ {n : ℕ} {L : NNReal} {ε : ℝ}
    (f : { f : EuclideanSpace ℝ (Fin n) → ℝ // f ∈ 𝒢⋆[L] })
    (x0 xBar : EuclideanSpace ℝ (Fin n)),
    (f, x0, xBar) ∈
        (_root_.BlackBoxOptimizationProblemClass.smoothUnconstrained n L ε).stoppingCriterion ↔
      _root_.ReasLib.IsEpsilonSolution f.1 x0 ε xBar)

#check (@_root_.BlackBoxOptimizationProblemClass.smoothUnconstrained_oracle_apply :
  ∀ {n : ℕ} {L : NNReal} {ε : ℝ}
    (f : { f : EuclideanSpace ℝ (Fin n) → ℝ // f ∈ 𝒢⋆[L] })
    (x : EuclideanSpace ℝ (Fin n)),
    (_root_.BlackBoxOptimizationProblemClass.smoothUnconstrained n L ε).oracle f x =
      (f.1 x, ∇ f.1 x))
