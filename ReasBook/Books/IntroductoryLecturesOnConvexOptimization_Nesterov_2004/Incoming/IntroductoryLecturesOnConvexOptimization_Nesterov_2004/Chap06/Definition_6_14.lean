/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Proposition_2_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_11
import ReasLib.Analysis.Convex.Entropy

open scoped BigOperators
open scoped StandardSimplex

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_14.lean
Definition 6.14 gives the normalized entropy prox function `x ↦ log n + ∑ᵢ xᵢ log xᵢ` on
the standard simplex `Δ[n]` for positive `n`. Taking dimensions `n` and `m` gives the textbook
pair `(d₁, d₂)`. -/
#check (_root_.normalizedEntropyProxFunction : (n : ℕ+) → Δ[n] → ℝ)

#check (_root_.normalizedEntropyProxFunction_apply : ∀ (n : ℕ+) (x : Δ[n]),
  normalizedEntropyProxFunction n x =
    Real.log (n : ℝ) + ∑ i : Fin (n : ℕ), x i * Real.log (x i))

/- The ambient coordinate `ℓ₁` seminorm is the sum of coordinate absolute values.
The formula applies in dimensions `n` and `m` for the two simplex factors. -/
example (n : ℕ+) (x : EuclideanSpace ℝ (Fin (n : ℕ))) :
    EuclideanSpace.l1Seminorm (n : ℕ) x = ∑ i : Fin (n : ℕ), |x i| := by
  change EuclideanSpace.l1Norm x = _
  exact EuclideanSpace.l1Norm_eq_sum_abs x
