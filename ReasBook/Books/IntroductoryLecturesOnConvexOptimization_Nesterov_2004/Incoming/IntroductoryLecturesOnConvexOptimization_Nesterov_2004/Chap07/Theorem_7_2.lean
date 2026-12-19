/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.Subgradient.RelativeScale

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Theorem_7_2.lean
Theorem 7.2 [Chapter7_1.json:15]. At the fixed radius `rhoHat`, the stagewise
subgradient approximation estimate gives the one-sided relative-value bound at
the natural floor of `1 / (α⁴ * δ²)`. The floor comparison is the specialization
of `Nat.lt_floor_add_one` at this real threshold.
-/
#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.value_le_one_add_mul_of_inverse_sqrt_gap :
    ∀ {X : Type u} (f : X → ℝ) (G : ℕ → ℝ → X) (rhoHat α δ fStar : ℝ)
    (hα : 0 < α) (hδ : 0 < δ) (hfStar_nonneg : 0 ≤ fStar)
    (hEstimate :
      ∀ k : ℕ,
        f (G k rhoHat) - fStar ≤
          (1 / (α ^ (2 : ℕ) * Real.sqrt (k + 1 : ℝ))) * fStar),
    f (G (Nat.floor (1 / (α ^ (4 : ℕ) * δ ^ (2 : ℕ)))) rhoHat) ≤ (1 + δ) * fStar)
