/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convergence.RateBound

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_2_5.lean
Definition 1.2.5 expresses sublinear convergence by a signed power-law upper bound
on the real sequence `r`. Some real coefficient `c > 0` and real exponent `p > 0`
satisfy `r k ≤ c / Real.rpow (k : ℝ) p` at every positive natural index.
An inverse-square-root estimate gives the exponent `1 / 2`. For a nonnegative
sequence tending to zero, the same estimate gives the eventual comparison rate
of Definition 1.6.9, represented by `HasErrorRate`. The square-root estimate
also gives the iteration threshold `(c / ε)^2` for a positive tolerance `ε`.
The neighboring rate predicates in Definitions 1.2.6 and 1.2.7 concern fixed
parameters, whereas this definition quantifies over the coefficient and exponent.
-/
#check (_root_.HasPowerLawBound : (ℕ → ℝ) → Prop)

#check (_root_.hasPowerLawBound_iff :
  ∀ r : ℕ → ℝ, HasPowerLawBound r ↔
    ∃ c > 0, ∃ p > 0, ∀ ⦃k : ℕ⦄, 0 < k → r k ≤ c / Real.rpow (k : ℝ) p)

#check (_root_.exists_power_law_bound_of_sqrt_bound :
  ∀ {r : ℕ → ℝ} {c : ℝ},
    (∀ ⦃k : ℕ⦄, 0 < k → r k ≤ c / Real.sqrt (k : ℝ)) →
      ∃ C > 0, ∃ p > 0, ∀ ⦃k : ℕ⦄, 0 < k → r k ≤ C / Real.rpow (k : ℝ) p)

#check (_root_.IsNonnegNullSequence.hasErrorRate_of_sqrt_bound :
  ∀ {r : ℕ → ℝ} {c : ℝ}, IsNonnegNullSequence r →
    (∀ ⦃N : ℕ⦄, 0 < N → r N ≤ c / Real.sqrt (N : ℝ)) →
      HasErrorRate r (fun N : ℕ ↦ 1 / Real.sqrt (N : ℝ)))

#check (_root_.sqrt_rate_complexity_bound :
  ∀ {r : ℕ → ℝ} {c ε : ℝ},
    (∀ ⦃k : ℕ⦄, 0 < k → r k ≤ c / Real.sqrt (k : ℝ)) →
      0 < ε → ∀ {k : ℕ}, 0 < k → (c / ε) ^ (2 : ℕ) ≤ (k : ℝ) → r k ≤ ε)
