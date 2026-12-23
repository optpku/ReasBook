/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convergence.RateBound

open Asymptotics Filter

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_6_9.lean
A minimization process has convergence rate of order `φ` when its real optimization error
sequence `r` is nonnegative, converges to zero, and satisfies `r N ≤ C * φ N` for all
sufficiently large `N` with one constant `C > 0`. The comparison is a signed upper bound.
The resulting Big-O estimate uses absolute values, and the square-root rate specializes
the comparison sequence to `fun N ↦ 1 / Real.sqrt (N : ℝ)`.
-/
#check (_root_.HasErrorRate : (ℕ → ℝ) → (ℕ → ℝ) → Prop)

#check (_root_.IsNonnegNullSequence : (ℕ → ℝ) → Prop)

#check (_root_.IsNonnegNullSequence.nonneg :
  ∀ {r : ℕ → ℝ}, IsNonnegNullSequence r → ∀ N : ℕ, 0 ≤ r N)

#check (_root_.IsNonnegNullSequence.tendsto_zero :
  ∀ {r : ℕ → ℝ}, IsNonnegNullSequence r → Tendsto r atTop (nhds 0))

#check (_root_.HasErrorRate.error :
  ∀ {r φ : ℕ → ℝ}, HasErrorRate r φ → IsNonnegNullSequence r)

#check (_root_.HasErrorRate.bound :
  ∀ {r φ : ℕ → ℝ}, HasErrorRate r φ → ∃ C > 0, ∀ᶠ N in atTop, r N ≤ C * φ N)

#check (_root_.HasErrorRate.isBigO :
  ∀ {r φ : ℕ → ℝ}, HasErrorRate r φ → r =O[atTop] φ)
