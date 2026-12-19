/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Composition

universe u v w

variable {𝕜 : Type u} [Semiring 𝕜] [PartialOrder 𝕜]
variable {X : Type v} [AddCommMonoid X] [SMul 𝕜 X]
variable {Y : Type w} [AddCommMonoid Y] [PartialOrder Y] [SMul 𝕜 Y]
variable {Z : Type*} [AddCommMonoid Z] [PartialOrder Z] [SMul 𝕜 Z]
variable {domψ : Set X} {ψ : X → Y} {φ : Y → Z}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_9.lean
Theorem 3.1.9 gives convexity of `φ ∘ ψ` on `domψ` when `ψ` is convex there
and `φ` is convex and nondecreasing on all of `Y`. The containing-set rule
`ConvexOn.comp_of_monotoneOn` applies with `I = Set.univ`. A restriction to
`ConvexOn 𝕜 (ψ '' domψ) φ` would additionally require the image to be convex.
-/
#check (_root_.ConvexOn.comp_of_monotone :
  ConvexOn 𝕜 Set.univ φ → ConvexOn 𝕜 domψ ψ → Monotone φ → ConvexOn 𝕜 domψ (φ ∘ ψ))
