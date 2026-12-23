/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_2_3

universe u v

open scoped ConvexAnalysis

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_7.lean
Theorem 3.1.7. The constrained partial infimum takes the `EReal` infimum of the
objective values in each feasible fiber. An empty fiber gives `⊤`, and a fiber of
real values unbounded below gives `⊥`. The domain `dom` excludes both infinities,
and `extendedRealRealPart` takes the real part there via `EReal.toReal`.

For a convex feasible set `Q` and an objective whose real part is convex on its
finite-value domain, the constrained partial infimum has a convex real part on
its own finite-value domain. The hypothesis `Q ⊆ dom φ` ensures pointwise
finiteness on `Q`. The separate hypothesis on nonempty feasible fibers ensures
their infima are finite. -/
#check (_root_.partialInfProjection_convexOn : ∀ {X : Type u} {Y : Type v}
    [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    {Q : Set (X × Y)} {φ : X × Y → EReal}
    (hQ : Convex ℝ Q)
    (hφ : ConvexOn ℝ (dom φ) (extendedRealRealPart φ))
    (hQdom : Q ⊆ dom φ)
    (hfinite :
      ∀ ⦃x : X⦄, (∃ y : Y, (x, y) ∈ Q) →
        x ∈ dom (partialInfProjection Q φ)),
    ConvexOn ℝ (dom (partialInfProjection Q φ))
      (extendedRealRealPart (partialInfProjection Q φ)))
