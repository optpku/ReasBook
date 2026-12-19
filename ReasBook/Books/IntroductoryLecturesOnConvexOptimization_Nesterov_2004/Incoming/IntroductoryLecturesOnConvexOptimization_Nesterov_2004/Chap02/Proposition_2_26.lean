/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_3

import ReasLib.Analysis.Convex.Secant
import ReasLib.Analysis.Convex.FiniteSecant

universe u

#check (_root_.ConvexOn.secant_lower_bound_left_shift :
  ∀ {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {s : Set 𝕜} {f : 𝕜 → 𝕜}, ConvexOn 𝕜 s f →
    ∀ {t1 t2 Delta : 𝕜}, t1 - Delta ∈ s → t2 ∈ s → 0 ≤ Delta → t1 < t2 →
      f (t1 - Delta) ≥ f t1 + (Delta / (t2 - t1)) * (f t1 - f t2))

#check (_root_.ConvexOn.strict_lt_and_secant_lower_bound_of_nonpos_right :
  ∀ {𝕜 : Type u} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {s : Set 𝕜} {f : 𝕜 → 𝕜}, ConvexOn 𝕜 s f →
    ∀ {t0 t1 t2 : 𝕜}, t0 ∈ s → t2 ∈ s → t0 < t1 → t1 ≤ t2 →
      0 < f t1 → f t2 ≤ 0 →
      t1 < t2 ∧ f t0 ≥ f t1 + ((t1 - t0) / (t2 - t1)) * f t1)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_26.lean
The left-shifted secant lower bound applies to the finite real values of a function such as
`t ↦ f^*(t; x̄; γ)` when its real part is convex on the finite domain. By
`mem_finite_domain_iff`, the shared `finite_domain f` equals the textbook's `dom f`
because both exclude the values `⊤` and `⊥`. Convexity of this domain places
`t1` between the two finite endpoints `t1 - Delta` and `t2` in the domain. -/
#check (_root_.secant_lower_bound_left_shift_of_finite_values :
  ∀ {f : ℝ → EReal}, ConvexOn ℝ (finite_domain f) (extendedRealRealPart f) →
    ∀ {t1 t2 Delta : ℝ}, t1 - Delta ∈ finite_domain f → t2 ∈ finite_domain f →
      0 ≤ Delta → t1 < t2 →
      extendedRealRealPart f (t1 - Delta) ≥
        extendedRealRealPart f t1 +
          (Delta / (t2 - t1)) * (extendedRealRealPart f t1 - extendedRealRealPart f t2))
