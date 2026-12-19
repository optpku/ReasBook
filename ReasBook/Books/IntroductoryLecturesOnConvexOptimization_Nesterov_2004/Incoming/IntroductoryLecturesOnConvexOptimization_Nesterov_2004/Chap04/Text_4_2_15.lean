/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convergence.InverseCubicBounds

universe u

/- Text 4.2.15 lies in the chapter's false-acceleration objective-gap transfer domain.

Sampled neighboring declarations:
* `acceleratedCubicRegularization_gap_le_inverse_cubic_rate` in `Theorem_4_2_3`, the chapter's
  owner inverse-cubic objective-gap estimate for accelerated cubic Newton iterates;
* `false_acceleration_gap_ge_gap_to_next_iterate_of_isMinOn` in `Text_4_2_16`, the next scalar
  bridge statement in the same false-acceleration discussion;
* `false_acceleration_gap_le_inverse_eighth_rate` in `Text_4_2_17`, the downstream scalar
  consequence that reuses the chapter-standard nonnegative constants `L3` and `R`.

Best owner abstraction:
* source-facing: the displayed two-thirds-index objective-gap estimate
  `f (x hatK) - f xStar ≤ 3^3 L3 R^3 / N^3`;
* core/canonical: the scalar inverse-cubic gap profile `gap k ≤ (L3 * R^3) / k^3`;
* bridge/view: the companion specialization from the scalar profile to the objective-gap sequence
  `gap k = f (x k) - f xStar`.

Primitive data:
* the displayed indices `N` and `hatK`;
* the chapter-standard nonnegative constants `L3` and `R`.
* the objective `f`, iterate sequence `x`, and comparison point `xStar`.

Derived API:
* the scalar companion theorem obtained by abstracting the objective gaps to a sequence `gap`;
* nonnegativity of the scalar prefactor, inherited from `L3 R : NNReal`.
-/

#check (_root_.Real.le_inverse_cubic_of_two_thirds_index :
    ∀ (gap : ℕ → ℝ) (N hatK : ℕ) (L3 R : NNReal),
    0 < N →
    (hatK : ℝ) = (2 / 3 : ℝ) * (N : ℝ) →
    (∀ ⦃k : ℕ⦄, 1 ≤ k →
        gap k ≤
          ((L3 : ℝ) * (R : ℝ) ^ (3 : ℕ)) / (k : ℝ) ^ (3 : ℕ)) →
    gap hatK ≤
      ((3 : ℝ) ^ (3 : ℕ) * ((L3 : ℝ) * (R : ℝ) ^ (3 : ℕ))) / (N : ℝ) ^ (3 : ℕ))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_15.lean
Text 4.2.15: if the objective gaps along an iterate sequence satisfy the inverse-cubic estimate
`gap k ≤ (L3 * R^3) / k^3` for every integer `k ≥ 1`, then at any index `hatK` with
`(hatK : ℝ) = (2 / 3) * N` one has
`f (x hatK) - f xStar ≤ 3^3 * L3 * R^3 / N^3`. -/
#check (_root_.Real.objective_gap_le_inverse_cubic_of_two_thirds_index :
    ∀ {E : Type u} (f : E → ℝ) (x : ℕ → E) (xStar : E) (N hatK : ℕ) (L3 R : NNReal),
    0 < N →
    (hatK : ℝ) = (2 / 3 : ℝ) * (N : ℝ) →
    (∀ ⦃k : ℕ⦄, 1 ≤ k →
        f (x k) - f xStar ≤
          ((L3 : ℝ) * (R : ℝ) ^ (3 : ℕ)) / (k : ℝ) ^ (3 : ℕ)) →
    f (x hatK) - f xStar ≤
      ((3 : ℝ) ^ (3 : ℕ) * ((L3 : ℝ) * (R : ℝ) ^ (3 : ℕ))) / (N : ℝ) ^ (3 : ℕ))
