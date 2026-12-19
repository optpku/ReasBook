/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Composition

universe u v w x

variable {𝕜 : Type u} [Semiring 𝕜] [PartialOrder 𝕜]
variable {X : Type v} [AddCommMonoid X] [SMul 𝕜 X]
variable {Y : Type w} [AddCommMonoid Y] [PartialOrder Y] [SMul 𝕜 Y]
variable {Z : Type x} [AddCommMonoid Z] [PartialOrder Z] [SMul 𝕜 Z]
variable {domψ : Set X} {I : Set Y} {ψ : X → Y} {φ : Y → Z}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_2_5.lean
Theorem 3.1.2.5. If `ψ` is convex on `domψ` and `φ` is convex and
nondecreasing on a convex set `I` containing the image of `domψ` under `ψ`,
then `φ ∘ ψ` is convex on `domψ`. The textbook real-interval statement
is the specialization `𝕜 = ℝ`, `Y = Z = ℝ`. The containing-set hypothesis
is expressed by `Set.MapsTo ψ domψ I`. -/
#check (_root_.ConvexOn.comp_of_monotoneOn :
  ConvexOn 𝕜 I φ → ConvexOn 𝕜 domψ ψ → MonotoneOn φ I →
    Set.MapsTo ψ domψ I → ConvexOn 𝕜 domψ (φ ∘ ψ))
