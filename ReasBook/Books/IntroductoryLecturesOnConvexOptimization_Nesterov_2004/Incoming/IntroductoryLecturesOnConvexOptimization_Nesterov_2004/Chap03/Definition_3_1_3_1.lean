/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_3
import ReasLib.Analysis.Calculus.DirectionalDerivative

universe u

open Filter Set
open scoped ConvexAnalysis Topology

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_3_1.lean
Definition 3.1.3.1 uses the right derivative at zero of the real part of
`α ↦ f (x + α • p)` on `Ici 0`. The base point and sufficiently short positive steps
must lie in the chapter's finite-value domain `dom f`. The zero direction gives a
constant ray and derivative zero at every finite base point. Directional differentiability
in a given direction means that a finite derivative exists, and that derivative is unique.
The ray construction uses only addition and real scalar multiplication, so the definition
applies over any real module with an additive commutative monoid, including the Euclidean space
of the textbook.
-/
#check (_root_.HasDirectionalDerivAt :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E], (E → EReal) → E → E → ℝ → Prop)

#check (_root_.HasDirectionalDerivAt.mem_dom :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal} {x p : E} {d : ℝ},
    HasDirectionalDerivAt f x p d → x ∈ dom f)

#check (_root_.HasDirectionalDerivAt.eventually_mem_dom :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal} {x p : E} {d : ℝ},
    HasDirectionalDerivAt f x p d → ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), x + α • p ∈ dom f)

#check (_root_.HasDirectionalDerivAt.hasDerivWithinAt :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal} {x p : E} {d : ℝ},
    HasDirectionalDerivAt f x p d →
      HasDerivWithinAt (fun α ↦ extendedRealRealPart f (x + α • p)) d (Ici (0 : ℝ)) 0)

#check (_root_.DirectionallyDifferentiableAt :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E], (E → EReal) → E → E → Prop)

#check (_root_.directionallyDifferentiableAt_iff_exists_hasDirectionalDerivAt :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal} {x p : E},
    DirectionallyDifferentiableAt f x p ↔ ∃ d : ℝ, HasDirectionalDerivAt f x p d)

#check (_root_.HasDirectionalDerivAt.unique :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal} {x p : E} {d₁ d₂ : ℝ},
    HasDirectionalDerivAt f x p d₁ → HasDirectionalDerivAt f x p d₂ → d₁ = d₂)

#check (_root_.HasDirectionalDerivAt.zero :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal} {x : E},
    x ∈ dom f → HasDirectionalDerivAt f x 0 0)
