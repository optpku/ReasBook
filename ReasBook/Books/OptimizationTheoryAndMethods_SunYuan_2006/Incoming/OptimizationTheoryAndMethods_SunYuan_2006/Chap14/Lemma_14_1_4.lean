/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_1_2
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_1_1
import ReasLib.Analysis.Calculus.ClarkeDifferential.Continuity
import ReasLib.Analysis.Calculus.ClarkeDifferential.Sum
import ReasLib.Analysis.Calculus.ClarkeDifferential.ChainRule
import ReasLib.Analysis.InnerProductSpace.CoordinateLipschitz

open scoped BigOperators ClarkeDifferential ClarkeDirectionalDerivative Pointwise Topology

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} [FiniteDimensional ℝ E]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/Lemma_14_1_4.lean
Chapter14 Lemma 14.1.4 (1): the canonical Clarke-differential membership criterion. -/
#check (_root_.mem_clarkeDifferential_iff :
  ∀ (f : E → ℝ) (x : E) (ξ : StrongDual ℝ E),
    ξ ∈ (∂ᶜ f) x ↔ ∀ d : E, (ξ d : EReal) ≤ fᵒ(x; d))

/- Chapter14 Lemma 14.1.4 (2): if `f` is Lipschitz near `x`, then the weak-* image of
`(∂ᶜ f) x` in `WeakDual ℝ E` is the intersection over all radii `δ > 0` of the weak-*
closed convex hulls of the unions of the nearby weak-* images of the Clarke differentials
`(∂ᶜ f) y` for `y ∈ Metric.closedBall x δ`. -/
#check (_root_.toWeakDual_image_clarkeDifferential_eq_iInter_closedConvexHull_iUnion :
  ∀ (f : E → ℝ) (x : E) (h_local : LocallyLipschitzAt f x),
    StrongDual.toWeakDual '' (∂ᶜ f) x =
      ⋂ (δ : ℝ) (_ : 0 < δ),
        closedConvexHull ℝ
          (⋃ y ∈ Metric.closedBall x δ, StrongDual.toWeakDual '' (∂ᶜ f) y))

/- Chapter14 Lemma 14.1.4 (3): if `E` is finite-dimensional, then the Clarke differential
`∂ f` is upper hemicontinuous on the locus where `f` is locally Lipschitz. -/
#check (_root_.clarkeDifferential_upperHemicontinuousOn_of_finiteDimensional :
  ∀ (f : E → ℝ),
    UpperHemicontinuousOn (∂ᶜ f) {x : E | LocallyLipschitzAt f x})

/- Chapter14 Lemma 14.1.4 (4): a finite sum of functions indexed by a finite set `s` that are
Lipschitz near `x` is again Lipschitz near `x`. -/
#check (_root_.locallyLipschitzAt_finsetSum :
  ∀ {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (h_local : ∀ i ∈ s, LocallyLipschitzAt (f i) x),
    LocallyLipschitzAt (fun y ↦ s.sum fun i ↦ f i y) x)

/- Chapter14 Lemma 14.1.4 (5): if each `f i` in a finite family indexed by `s` is Lipschitz
near `x`, then the Clarke differential of the finite sum is contained in the pointwise sum of the
Clarke differentials of the summands. -/
#check (_root_.clarkeDifferential_finsetSum_subset :
  ∀ {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (h_local : ∀ i ∈ s, LocallyLipschitzAt (f i) x),
    (∂ᶜ (fun y ↦ s.sum fun i ↦ f i y)) x ⊆
      s.sum (fun i ↦ (∂ᶜ (f i)) x))

/- Chapter14 Lemma 14.1.4 (6): if every component of `h : E → ℝ^n` is Lipschitz near `x` and
`g : ℝ^n → ℝ` is Lipschitz near `h x`, then the composite `g ∘ h` is Lipschitz near `x`. -/
#check (_root_.locallyLipschitzAt_comp_of_components :
  ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : E → EuclideanSpace ℝ (Fin n)) (x : E)
    (h_local_h : ∀ i : Fin n, LocallyLipschitzAt (fun y ↦ h y i) x)
    (h_local_g : LocallyLipschitzAt g (h x)),
    LocallyLipschitzAt (fun y ↦ g (h y)) x)

/- Chapter14 Lemma 14.1.4 (7): if `f = g ∘ h`, every component `h_i` is Lipschitz near `x`,
and `g` is Lipschitz near `h x`, then the image of `∂ f(x)` in `WeakDual ℝ E` is contained in the
weak-* closed convex hull of the finite sums `∑ i, α_i • ξ_i` with `ξ_i ∈ ∂ h_i(x)` and
`α ∈ ∂ g(h x)`, where the coefficient `α_i` is the value of the codomain dual element `α` on the
`i`-th standard basis vector. -/
#check (_root_.clarkeDifferential_comp_subset_weakClosedConvexHull :
  ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) (h : E → EuclideanSpace ℝ (Fin n)) (x : E)
    (h_local_h : ∀ i : Fin n, LocallyLipschitzAt (fun y ↦ h y i) x)
    (h_local_g : LocallyLipschitzAt g (h x)),
    StrongDual.toWeakDual ''
        (∂ᶜ (fun y ↦ g (h y))) x ⊆
      (closedConvexHull ℝ)
        ((fun p : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) × (Fin n → StrongDual ℝ E) ↦
            (StrongDual.toWeakDual
              (∑ i : Fin n, (p.1 (EuclideanSpace.single i (1 : ℝ))) • p.2 i) :
                (WeakDual ℝ E))) ''
          {p : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) × (Fin n → StrongDual ℝ E) |
            p.1 ∈ (∂ᶜ g) (h x) ∧
              ∀ i : Fin n, p.2 i ∈ (∂ᶜ (fun y ↦ h y i)) x}))
