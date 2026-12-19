/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.AsymptoticComplexity

open Asymptotics

/- Proposition 7.4 concerns the arithmetic work in one iteration of the support-function
smoothing method `S_N(R)` from Algorithm 7.3. Along `n → ∞` with `0 < p < n (n + 1) / 2`,
the gradient, Frobenius projection, and auxiliary vector computations in `ℝ^p` have work
bounds `O(p n^2)`, `O(n^3)`, and `O(p^2)` respectively. The proposition bounds their
pointwise sum by `O(n^2 (n + p))`. Proposition 7.5 treats the related preliminary
Frobenius-Gram computation, and Proposition 7.6 uses the same dimension regime.

The mixed profile `p n^2 + n^3` equals `n^2 (n + p)`. The dimension restriction lets this
scale also absorb `p^2`, so it bounds the sum of all three comparison profiles.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_4.lean -/
#check (_root_.AsymptoticComplexity.iterationWork_isBigO_n_sq_mul_n_add_p :
    ∀ (gradientWork projectionWork auxiliaryWork : AsymptoticComplexity.DimPair → ℝ),
    (gradientWork =O[AsymptoticComplexity.restrictedDimensionFilter]
      (fun dims ↦ (dims.2 : ℝ) * (dims.1 : ℝ) ^ (2 : ℕ))) →
    (projectionWork =O[AsymptoticComplexity.restrictedDimensionFilter]
      (fun dims ↦ (dims.1 : ℝ) ^ (3 : ℕ))) →
    (auxiliaryWork =O[AsymptoticComplexity.restrictedDimensionFilter]
      (fun dims ↦ (dims.2 : ℝ) ^ (2 : ℕ))) →
    (fun dims ↦ gradientWork dims + projectionWork dims + auxiliaryWork dims) =O[
      AsymptoticComplexity.restrictedDimensionFilter]
      (fun dims ↦ (dims.1 : ℝ) ^ (2 : ℕ) * ((dims.1 : ℝ) + dims.2)))
