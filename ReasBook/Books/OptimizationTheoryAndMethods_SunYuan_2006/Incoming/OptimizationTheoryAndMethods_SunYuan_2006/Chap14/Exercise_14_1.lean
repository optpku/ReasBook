/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_1_1

noncomputable section

/-
Domain sampling:
* primary domain: nonsmooth directional-derivative / Clarke generalized directional-derivative
  API
* inspected ambient mathlib owners: `HasDerivWithinAt`, `derivWithin`, `Filter.limsup`
* inspected project owners: `HasDirectionalDerivWithinAt`, `directionalDerivWithin`,
  `upperDiniDirectionalDerivWithin`, `clarkeDirectionalDerivWithin`, `LocallyLipschitzWithinAt`
* source/core/bridge triage:
  - source-facing: the within-domain Chapter 14 owners from `Definition_14_1_extra_1`
  - core/canonical: the whole-space Chapter 14 owners from `Definition_14_1_2`
  - bridge/view: the whole-space property theorems from `Lemma_14_1_1`
  - this exercise introduces no new owner
* primitive data vs derived API:
  - primitive/source-facing owners: `HasDirectionalDerivWithinAt`, `directionalDerivWithin`,
    `upperDiniDirectionalDerivWithin`, `clarkeDirectionalDerivWithin`,
    `LocallyLipschitzWithinAt`
  - derived bridge/theorem API:
    `upperDiniDirectionalDerivWithin_eq_of_hasDirectionalDerivWithinAt`,
    `upperDiniDirectionalDerivWithin_le_clarkeDirectionalDerivWithin`, and the whole-space
    properties from `Lemma_14_1_1`
-/

open scoped Topology ClarkeDirectionalDerivative

universe u v

section

variable {X : Type u} {Z : Type v}
variable [PseudoEMetricSpace X] [PseudoEMetricSpace Z]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/Exercise_14_1.lean
Chapter 14 Exercise 14.1 uses the within-domain notions and comparisons from
`Definition_14_1_extra_1.lean` and the whole-space Clarke laws from `Lemma_14_1_1.lean`.
These Chapter 14 bridges expose the canonical API from the ReasLib modules
`Analysis.MetricSpace.Lipschitz`, `Analysis.Calculus.RightDirectionalDerivative`,
`Analysis.Calculus.DiniDirectionalDerivative`, and
`Analysis.Calculus.ClarkeDirectionalDerivative`. -/
#check (_root_.LocallyLipschitzWithinAt :
  ∀ Y : Set X, (X → Z) → Y → Prop)

end

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

#check (_root_.HasDirectionalDerivWithinAt :
  ∀ Y : Set X, (X → ℝ) → ℝ → Y → X → Prop)

#check (_root_.directionalDerivWithin :
  ∀ Y : Set X, (X → ℝ) → Y → X → ℝ)

#check (_root_.upperDiniDirectionalDerivWithin :
  ∀ Y : Set X, (X → ℝ) → Y → X → EReal)

#check (_root_.clarkeDirectionalDerivWithin :
  ∀ Y : Set X, (X → ℝ) → Y → X → EReal)

#check (_root_.upperDiniDirectionalDerivWithin_eq_of_hasDirectionalDerivWithinAt :
  ∀ {Y : Set X} {f : X → ℝ} {f' : ℝ} {x : Y} {d : X},
    HasDirectionalDerivWithinAt Y f f' x d →
      upperDiniDirectionalDerivWithin Y f x d = (f' : EReal))

#check (_root_.upperDiniDirectionalDerivWithin_le_clarkeDirectionalDerivWithin :
  ∀ {Y : Set X} {f : X → ℝ} {x : Y} {d : X},
    LocallyLipschitzWithinAt Y f x →
      upperDiniDirectionalDerivWithin Y f x d ≤ clarkeDirectionalDerivWithin Y f x d)

end

#check (_root_.clarkeDirectionalDerivative_posHomogeneous :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (h_lipschitz : LocallyLipschitzAt f x)
    (d : E)
    (lam : ℝ)
    (h_lam : 0 ≤ lam),
    fᵒ(x; lam • d) = lam * fᵒ(x; d))

#check (_root_.clarkeDirectionalDerivative_subadditive :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (h_lipschitz : LocallyLipschitzAt f x)
    (d₁ d₂ : E),
    fᵒ(x; d₁ + d₂) ≤ fᵒ(x; d₁) + fᵒ(x; d₂))

#check (_root_.clarkeDirectionalDerivative_abs_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (d : E)
    (K : NNReal)
    (h_lipschitz : ∃ ε : ℝ, 0 < ε ∧ LipschitzOnWith K f (Metric.closedBall x ε)),
    abs (clarkeDirectionalDerivReal f x d) ≤ (K : ℝ) * ‖d‖)

#check (_root_.clarkeDirectionalDerivative_lipschitz :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (h_lipschitz : LocallyLipschitzAt f x),
    ∃ K : NNReal, LipschitzWith K (fun d ↦ clarkeDirectionalDerivReal f x d))

#check (_root_.clarkeDirectionalDerivative_upperSemicontinuousAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (h_lipschitz : LocallyLipschitzAt f x)
    (d : E),
    UpperSemicontinuousAt (fun p : E × E ↦ fᵒ(p.1; p.2)) (x, d))

#check (_root_.clarkeDirectionalDerivative_neg_direction :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E)
    (h_lipschitz : LocallyLipschitzAt f x)
    (d : E),
    fᵒ(x; -d) = (-f)ᵒ(x; d))
