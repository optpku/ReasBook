/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.QuasiNewton.AbsoluteAccuracy

universe u

#check (_root_.QuasiNewton.absoluteAccuracyDelta : ℝ → ℝ → ℝ → ℝ)

#check (_root_.QuasiNewton.absoluteAccuracyDelta_def :
  ∀ (ε L R : ℝ),
    _root_.QuasiNewton.absoluteAccuracyDelta ε L R =
      ε / (ε + 2 * L * R))

#check (_root_.QuasiNewton.absoluteAccuracyIterationBound : ℕ+ → ℝ → ℝ → ℝ → ℝ)

#check (_root_.QuasiNewton.absoluteAccuracyIterationBound_def :
  ∀ (n : ℕ+) (ε L R : ℝ),
    _root_.QuasiNewton.absoluteAccuracyIterationBound n ε L R =
      let δ := _root_.QuasiNewton.absoluteAccuracyDelta ε L R
      ((n : ℝ) / δ) * Real.log (1 + (L * R) / ((n : ℝ) * ε * (1 - δ))))

#check (_root_.QuasiNewton.absoluteAccuracyIterationBound_eq_closedForm :
  ∀ (n : ℕ+) {ε L R : ℝ}, 0 < ε → 0 < ε + 2 * L * R → L * R ≠ 0 →
    _root_.QuasiNewton.absoluteAccuracyIterationBound n ε L R =
      (n : ℝ) * (1 + (2 * L * R) / ε) *
        Real.log (1 + (ε + 2 * L * R) / (2 * (n : ℝ) * ε)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_41.lean
Proposition 7.41 converts the mixed-accuracy gap estimate into a one-sided absolute-accuracy
bound using the logarithmic iteration threshold and the specialization δ(ε) = ε / (ε + 2 L R).
-/
#check (_root_.QuasiNewton.absolute_accuracy_of_iteration_bound :
  ∀ {X : Type u} (φ : X → ℝ) (xkStar : X) (φStar : ℝ)
    (n : ℕ+) (k : ℕ) (L R ε : ℝ),
    0 < L → 0 < R → 0 < ε →
    (φ xkStar - φStar ≤
        let δ := _root_.QuasiNewton.absoluteAccuracyDelta ε L R
        L * R *
          (δ / (1 - δ) +
            1 /
              (2 * (n : ℝ) *
                (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1) *
                (1 - δ)))) →
    _root_.QuasiNewton.absoluteAccuracyIterationBound n ε L R ≤ (k : ℝ) →
    φ xkStar ≤ φStar + ε)
