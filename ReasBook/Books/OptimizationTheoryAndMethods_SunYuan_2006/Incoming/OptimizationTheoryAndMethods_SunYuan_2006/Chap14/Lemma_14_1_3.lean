/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_1_1
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_1_2
import ReasLib.Analysis.Calculus.ClarkeDifferential

open scoped ClarkeDirectionalDerivative ClarkeDifferential

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/Lemma_14_1_3.lean
Chapter14 Lemma 14.1.3 (1): if `f` is Lipschitz near `x`, then the Clarke differential
`(∂ᶜ f) x = ∂ᶜ f(x)` is nonempty. -/
#check (_root_.clarkeDifferential_nonempty_of_locallyLipschitzAt :
    ∀ (f : X → ℝ) (x : X) (_ : LocallyLipschitzAt f x),
    ((∂ᶜ f) x).Nonempty)

/- Chapter14 Lemma 14.1.3 (2): if `f` is Lipschitz near `x`, then the Clarke differential
`(∂ᶜ f) x = ∂ᶜ f(x)` is convex. -/
#check (_root_.convex_clarkeDifferential_of_locallyLipschitzAt :
    ∀ (f : X → ℝ) (x : X) (_ : LocallyLipschitzAt f x),
    Convex ℝ ((∂ᶜ f) x))

/- Chapter14 Lemma 14.1.3 (3): if `f` is Lipschitz near `x`, then
`(∂ᶜ f) x = ∂ᶜ f(x)` is weak-* compact, expressed as compactness of its image in
`WeakDual ℝ X`. -/
#check (_root_.isCompact_toWeakDual_image_clarkeDifferential_of_locallyLipschitzAt :
    ∀ (f : X → ℝ) (x : X) (_ : LocallyLipschitzAt f x),
    IsCompact (StrongDual.toWeakDual '' (∂ᶜ f) x))

/- Chapter14 Lemma 14.1.3 (4): if `f` is `K`-Lipschitz on some closed ball centered at `x`,
then every generalized gradient `ξ ∈ ∂ᶜ f(x)` satisfies `‖ξ‖ ≤ K`. -/
#check (_root_.norm_le_of_mem_clarkeDifferential_of_closedBallLipschitz :
    ∀ (f : X → ℝ) (x : X) (K : NNReal) {ξ : StrongDual ℝ X}
    (_ : ∃ ε : ℝ, (0 : ℝ) < ε ∧ LipschitzOnWith K f (Metric.closedBall x ε))
    (_ : ξ ∈ (∂ᶜ f) x),
    ‖ξ‖ ≤ (K : ℝ))

/- Chapter14 Lemma 14.1.3 (5): if `f` is Lipschitz near `x`, then for every direction `d` the
finite real-valued Clarke directional derivative is the maximum of the pairing `ξ d`
over `ξ ∈ ∂ᶜ f(x)`, formalized as an `IsGreatest` statement for the image set `(14.1.20)`. -/
#check (_root_.isGreatest_eval_clarkeDifferential :
    ∀ (f : X → ℝ) (x d : X) (_ : LocallyLipschitzAt f x),
    IsGreatest
      ((fun ξ : StrongDual ℝ X ↦ ξ d) '' (∂ᶜ f) x)
      (clarkeDirectionalDerivReal f x d))

/- Real directional derivative laws, domination criteria, and directional attainment. -/

#check (_root_.mem_clarkeDifferential_real_iff_of_locallyLipschitzAt :
    ∀ (f : X → ℝ) (x : X) (_ : LocallyLipschitzAt f x) (ξ : StrongDual ℝ X),
    ξ ∈ (∂ᶜ f) x ↔ ∀ d : X, ξ d ≤ clarkeDirectionalDerivReal f x d)

#check (_root_.clarkeDirectionalDerivReal_zero_of_locallyLipschitzAt :
    ∀ (f : X → ℝ) (x : X) (_ : LocallyLipschitzAt f x),
    clarkeDirectionalDerivReal f x (0 : X) = 0)

#check (_root_.clarkeDirectionalDerivReal_subadditive :
    ∀ (f : X → ℝ) (x : X) (_ : LocallyLipschitzAt f x) (d₁ d₂ : X),
    clarkeDirectionalDerivReal f x (d₁ + d₂) ≤
      clarkeDirectionalDerivReal f x d₁ + clarkeDirectionalDerivReal f x d₂)

#check (_root_.smul_clarkeDirectionalDerivReal_le_of_locallyLipschitzAt :
    ∀ (f : X → ℝ) (x d : X) (_ : LocallyLipschitzAt f x) (a : ℝ),
    a * clarkeDirectionalDerivReal f x d ≤ clarkeDirectionalDerivReal f x (a • d))

#check (_root_.exists_mem_clarkeDifferential_eval_eq :
    ∀ (f : X → ℝ) (x d : X) (_ : LocallyLipschitzAt f x),
    ∃ ξ : StrongDual ℝ X, ξ ∈ (∂ᶜ f) x ∧ ξ d = clarkeDirectionalDerivReal f x d)

#check (_root_.toWeakDual_mem_image_clarkeDifferential_iff_of_locallyLipschitzAt :
    ∀ (f : X → ℝ) (x : X) (_ : LocallyLipschitzAt f x) (η : WeakDual ℝ X),
    η ∈ StrongDual.toWeakDual '' (∂ᶜ f) x ↔
      ∀ d : X, η d ≤ clarkeDirectionalDerivReal f x d)
