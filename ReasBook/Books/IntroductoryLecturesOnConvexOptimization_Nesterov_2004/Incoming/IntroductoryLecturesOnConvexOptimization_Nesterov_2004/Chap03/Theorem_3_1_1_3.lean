/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_3
import ReasLib.Analysis.Convex.FiniteEpigraph

universe u

noncomputable section

open scoped ConvexAnalysis

/-
The chapter notation `dom f` denotes the effective domain where `f` avoids both infinities.
On that domain, `extendedRealRealPart_le_iff` identifies the textbook `EReal` sublevel set
with the sublevel set of the finite real part. The textbook states the convexity result on
`ℝⁿ`. Its specialization below uses only the real module structure of the convexity predicate
in Definition 3.1.1.3.
-/

#check (_root_.finiteSublevelSet_eq_realPart : ∀ {X : Type u} (f : X → EReal) (β : ℝ),
  {x ∈ dom f | f x ≤ (β : EReal)} = {x ∈ dom f | extendedRealRealPart f x ≤ β})

section Convexity

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]
variable (f : X → EReal)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_1_3.lean
Theorem 3.1.1.3: If the finite real part of `f` is convex on `dom f`, then each of its sublevel
sets on that domain is convex by `ConvexOn.convex_le`. The checked equality
`finiteSublevelSet_eq_realPart` identifies these sets with the textbook sublevel sets
`{x ∈ dom f | f x ≤ β}`.
-/
#check (ConvexOn.convex_le :
    ConvexOn ℝ (dom f) (extendedRealRealPart f) →
      ∀ β : ℝ, Convex ℝ {x ∈ dom f | extendedRealRealPart f x ≤ β})

end Convexity

end
