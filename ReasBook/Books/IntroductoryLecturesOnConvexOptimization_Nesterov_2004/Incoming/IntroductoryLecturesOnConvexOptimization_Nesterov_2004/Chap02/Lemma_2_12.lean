/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Lemma_2_12.lean
If `f` is convex on `s`, its epigraph over `s` is convex. For the textbook whole-space
case, take real scalars, a real-valued function, and `s = Set.univ`, so the domain
membership condition is automatic. Mathlib also gives the characterization
`convexOn_iff_convex_epigraph`. A later Euclidean specialization appears in
`Chap03/Theorem_3_1_2`.
-/
#check (_root_.ConvexOn.convex_epigraph :
  ∀ {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E]
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [SMul 𝕜 E]
    [Module 𝕜 β] [PosSMulMono 𝕜 β] {s : Set E} {f : E → β},
    ConvexOn 𝕜 s f → Convex 𝕜 {p : E × β | p.1 ∈ s ∧ f p.1 ≤ p.2})
