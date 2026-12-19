/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Cone.Composition

universe u v w uR

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_6_3.lean
Definition 5.4.6.3 of Nesterov's Introductory Lectures on Convex Optimization.
The composition restricts the first coordinate to the domain `Q₁` and uses cone-order
domination to select an intermediate point for the downstream feasible set `Q₂`.
The power cone and entropy epigraph in Definitions 5.4.7.4 and 5.4.7.8 specialize this
construction. -/
#check (@_root_.coneCompositionFeasibleSet :
  ∀ {R : Type uR} {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
    [Semiring R] [PartialOrder R] [AddCommGroup E₂] [SMul R E₂],
    Set E₁ → ConvexCone R E₂ → (E₁ → E₂) → Set (E₂ × E₃) → Set (E₁ × E₃))

#check (@_root_.mem_coneCompositionFeasibleSet_iff :
  ∀ {R : Type uR} {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
    [Semiring R] [PartialOrder R] [AddCommGroup E₂] [SMul R E₂]
    (Q₁ : Set E₁) (K : ConvexCone R E₂) (ξ : E₁ → E₂)
    (Q₂ : Set (E₂ × E₃)) {p : E₁ × E₃},
    p ∈ coneCompositionFeasibleSet Q₁ K ξ Q₂ ↔
      ∃ y : E₂, p.1 ∈ Q₁ ∧ ξ p.1 - y ∈ K ∧ (y, p.2) ∈ Q₂)
