/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Algorithm_7_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_1
import ReasLib.Optimization.Algorithms.MatrixGame.RelativeScale

open ReasLib.Optimization
open ReasLib.DiagonalSimplex (Point Metric)
open scoped MatrixGameRelativeScaleNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Theorem_7_12.lean
Theorem 7.12 (1) bounds the stopping time for the nonnegative matrix-game relative-scale
method of Algorithm 7.10. Feasibility of every generated point, the positive feasible-set lower
bound `fStar`, and the initial estimate `f (x̂ 0) ≤ 2 √n fStar` give
`T ≤ 1 + log (2 √n)`. The stopping time is one greater than the first accepted index.
-/
#check (_root_.ReasLib.Optimization.MatrixGameRelativeScale.stoppingTime_le :
  ∀ {m n : ℕ+}
    {S : MatrixGameRelativeScale.Solver n} {f : Point n → ℝ}
    {fμ : ℝ → Point n → ℝ} {D : Metric n} {δ fStar : ℝ} {feasibleSet : Set (Point n)}
    (hTerminate : MatrixGameRelativeScale.Terminates m S f fμ D δ)
    (hGenerated_feasible : ∀ t : ℕ, x̂[m; S; f; fμ; D | δ] t ∈ feasibleSet)
    (hOptimal_value_le_of_feasible :
      ∀ (x : Point n) (_hx : x ∈ feasibleSet), fStar ≤ f x)
    (hfStar_pos : 0 < fStar)
    (hInitial_value_le :
      f (x̂[m; S; f; fμ; D | δ] 0) ≤ 2 * Real.sqrt (n : ℝ) * fStar),
    (MatrixGameRelativeScale.stoppingTime hTerminate : ℝ) ≤
      1 + Real.log (2 * Real.sqrt (n : ℝ)))

/- Total lower-level work in Algorithm 7.10 counts the steps through the accepted update. -/
#check (_root_.ReasLib.Optimization.MatrixGameRelativeScale.totalLowerLevelSteps :
  ∀ {m n : ℕ+}
    {S : MatrixGameRelativeScale.Solver n} {f : Point n → ℝ} {fμ : ℝ → Point n → ℝ} {D : Metric n} {δ : ℝ}
    (hTerminate : MatrixGameRelativeScale.Terminates m S f fμ D δ),
    ℕ)

/- Total work is the stopping time times the prescribed lower-level block length. -/
#check (_root_.ReasLib.Optimization.MatrixGameRelativeScale.totalLowerLevelSteps_def :
  ∀ {m n : ℕ+}
    {S : MatrixGameRelativeScale.Solver n} {f : Point n → ℝ} {fμ : ℝ → Point n → ℝ} {D : Metric n} {δ : ℝ}
    (hTerminate : MatrixGameRelativeScale.Terminates m S f fμ D δ),
    MatrixGameRelativeScale.totalLowerLevelSteps hTerminate =
      MatrixGameRelativeScale.stoppingTime hTerminate *
        MatrixGameRelativeScale.blockLength m n δ)

/- Each failed acceptance test yields exponential decay up to the preterminal point. -/
#check (_root_.ReasLib.Optimization.MatrixGameRelativeScale.value_le_exp_neg_until_stoppingIndex :
  ∀ {m n : ℕ+}
    {S : MatrixGameRelativeScale.Solver n} {f : Point n → ℝ}
    {fμ : ℝ → Point n → ℝ} {D : Metric n} {δ : ℝ}
    (hTerminate : MatrixGameRelativeScale.Terminates m S f fμ D δ),
    ∀ ⦃t : ℕ⦄, t ≤ MatrixGameRelativeScale.stoppingIndex hTerminate →
      f (x̂[m; S; f; fμ; D | δ] t) ≤ Real.exp (-(t : ℝ)) * f (x̂[m; S; f; fμ; D | δ] 0))

/- Theorem 7.12 (2) bounds the objective at the accepted output point from its terminal relative gap. -/
#check (_root_.ReasLib.Optimization.MatrixGameRelativeScale.outputPoint_value_le :
  ∀ {m n : ℕ+}
    {S : MatrixGameRelativeScale.Solver n} {f : Point n → ℝ}
    {fμ : ℝ → Point n → ℝ} {D : Metric n} {δ fStar : ℝ}
    (hTerminate : MatrixGameRelativeScale.Terminates m S f fμ D δ)
    (hδ : 0 < δ)
    (hTerminal_relative_gap :
      f (MatrixGameRelativeScale.outputPoint hTerminate) - fStar ≤
        (δ / (1 + δ)) * f (MatrixGameRelativeScale.outputPoint hTerminate)),
    f (MatrixGameRelativeScale.outputPoint hTerminate) ≤ (1 + δ) * fStar)

/- Theorem 7.12 (3) combines the stopping-time and block-length bounds. -/
#check (_root_.ReasLib.Optimization.MatrixGameRelativeScale.totalLowerLevelSteps_le :
  ∀ {m n : ℕ+}
    {S : MatrixGameRelativeScale.Solver n} {f : Point n → ℝ}
    {fμ : ℝ → Point n → ℝ} {D : Metric n} {δ fStar : ℝ} {feasibleSet : Set (Point n)}
    (hTerminate : MatrixGameRelativeScale.Terminates m S f fμ D δ)
    (hδ : 0 < δ)
    (hGenerated_feasible : ∀ t : ℕ, x̂[m; S; f; fμ; D | δ] t ∈ feasibleSet)
    (hOptimal_value_le_of_feasible :
      ∀ (x : Point n) (_hx : x ∈ feasibleSet), fStar ≤ f x)
    (hfStar_pos : 0 < fStar)
    (hInitial_value_le :
      f (x̂[m; S; f; fμ; D | δ] 0) ≤ 2 * Real.sqrt (n : ℝ) * fStar),
    (MatrixGameRelativeScale.totalLowerLevelSteps hTerminate : ℝ) ≤
      4 * Real.exp 1 * (1 + Real.log (2 * Real.sqrt (n : ℝ))) *
        Real.sqrt (2 * (n : ℝ) * Real.log (m : ℝ)) * (1 + 1 / δ))

/- The two bounds on the accepted value and positivity of `fStar` give the relative accuracy of Definition 7.1. -/
#check (_root_.ReasLib.Optimization.MatrixGameRelativeScale.outputPoint_isRelativeAccuracy :
  ∀ {m n : ℕ+}
    {S : MatrixGameRelativeScale.Solver n} {f : Point n → ℝ}
    {fμ : ℝ → Point n → ℝ} {D : Metric n} {δ fStar : ℝ}
    (hTerminate : MatrixGameRelativeScale.Terminates m S f fμ D δ)
    (hfStar_pos : 0 < fStar)
    (hOutput_value_ge : fStar ≤ f (MatrixGameRelativeScale.outputPoint hTerminate))
    (hOutput_value_le :
      f (MatrixGameRelativeScale.outputPoint hTerminate) ≤ (1 + δ) * fStar),
    IsRelativeAccuracy fStar δ (f (MatrixGameRelativeScale.outputPoint hTerminate)))
