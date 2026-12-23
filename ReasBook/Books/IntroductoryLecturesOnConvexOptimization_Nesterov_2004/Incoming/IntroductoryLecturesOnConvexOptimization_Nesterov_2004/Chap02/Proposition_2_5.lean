/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_14
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_12
import ReasLib.Analysis.Convex.Entropy

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_5.lean
Proposition 2.5. The entropy sum `∑ i, x i * Real.log (x i)` is 1-strongly convex on the
standard simplex for the coordinate ℓ₁ norm, including at boundary points. -/
#check (_root_.entropyFunction_strongConvexOnWith_l1_stdSimplex :
  ∀ n : ℕ, StrongConvexOnWith (simplexL1Seminorm n) 1 (stdSimplex ℝ (Fin n)) (entropyFunction n))

/- In Euclidean coordinates, the Hessian on the strict subprobability simplex has quadratic
form `∑ i, (h i)^2 / x i`, which bounds the square of the coordinate ℓ₁ norm. Approaching
the unit-mass simplex along segments from its points to an interior anchor extends the
inequality to the entire simplex. -/
#check (_root_.EuclideanSpace.entropyFunction_strongConvexOnWith_l1_preimage_stdSimplex :
  ∀ n : ℕ, StrongConvexOnWith
    (EuclideanSpace.l1Seminorm n) 1
    ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' stdSimplex ℝ (Fin n))
    (fun x : EuclideanSpace ℝ (Fin n) ↦ entropyFunction n (EuclideanSpace.equiv (Fin n) ℝ x)))
