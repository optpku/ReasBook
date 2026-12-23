/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_23
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Lemma_7_20
import ReasLib.Optimization.QuasiNewton.RelativeScaleBounds

open scoped PositiveDefMatrixNorm RelativeScaleTransformNotation

/- In the relative-scale high-order method, the estimating-sequence analysis uses the
half-square transform `f̂` and the squared positive-definite weighted norm induced by
`G0`. The preceding quasi-Newton metric analysis supplies the exponential lower bound
on the accumulated weight `A (k + 1)`. This lower bound ensures positivity of the
successor weight and turns the initial quadratic term into an explicit remainder.
The one-step inequalities then give the transformed-objective estimates for the best
points and the successor weighted averages. -/

#check (_root_.QuasiNewton.relativeScale_exp_gap_pos :
    ∀ {n : ℕ+} {δ : ℝ}
    (_ : 0 < δ)
    (k : ℕ),
      0 < Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1)

#check (_root_.QuasiNewton.relativeScale_weight_succ_pos :
    ∀ {n : ℕ+} {δ : ℝ} {L : NNRealˣ} {A : ℕ → ℝ}
    (_ : 0 < δ)
    (_ :
      ∀ k : ℕ,
        ((n : ℝ) / ((L : ℝ) ^ (2 : ℕ))) *
            (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1) ≤
          A (k + 1))
    (k : ℕ),
      0 < A (k + 1))

#check (_root_.QuasiNewton.relativeScale_quadratic_remainder_le :
    ∀ {n : ℕ+}
    {G0 : {G : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℝ // G.PosDef}}
    {δ : ℝ} {L : NNRealˣ} {A : ℕ → ℝ}
    {x0 xStar : EuclideanSpace ℝ (Fin (n : ℕ))}
    (_ : 0 < δ)
    (_ :
      ∀ k : ℕ,
        ((n : ℝ) / ((L : ℝ) ^ (2 : ℕ))) *
            (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1) ≤
          A (k + 1))
    (k : ℕ),
      (‖x0 - xStar‖[G0] ^ (2 : ℕ)) / (2 * A (k + 1)) ≤
      (((L : ℝ) ^ (2 : ℕ)) * ‖x0 - xStar‖[G0] ^ (2 : ℕ)) /
        (2 * (n : ℝ) * (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Theorem_7_21.lean
The relative-scale quasi-Newton best-point estimate follows by replacing the inverse
accumulated weight in the one-step bound with its explicit exponential upper bound. -/
#check (_root_.QuasiNewton.relativeScale_best_point_bound :
    ∀ {n : ℕ+} {f : EuclideanSpace ℝ (Fin (n : ℕ)) → ℝ}
    {G0 : {G : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℝ // G.PosDef}}
    {xStar : EuclideanSpace ℝ (Fin (n : ℕ))} {δ : ℝ} {L : NNRealˣ} {A : ℕ → ℝ}
    {x0 : EuclideanSpace ℝ (Fin (n : ℕ))}
    {xBest : ℕ → EuclideanSpace ℝ (Fin (n : ℕ))}
    (_ : 0 < δ)
    (_ :
      ∀ k : ℕ,
        (1 - δ) * f̂ (xBest k) ≤
          f̂ xStar + (‖x0 - xStar‖[G0] ^ (2 : ℕ)) / (2 * A (k + 1)))
    (_ :
      ∀ k : ℕ,
        ((n : ℝ) / ((L : ℝ) ^ (2 : ℕ))) *
            (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1) ≤
          A (k + 1))
    (k : ℕ),
      (1 - δ) * f̂ (xBest k) ≤
      f̂ xStar +
        (((L : ℝ) ^ (2 : ℕ)) * ‖x0 - xStar‖[G0] ^ (2 : ℕ)) /
          (2 * (n : ℝ) * (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1)))

#check (_root_.QuasiNewton.relativeScale_weighted_average_bound :
    ∀ {n : ℕ+} {f : EuclideanSpace ℝ (Fin (n : ℕ)) → ℝ}
    {G0 : {G : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℝ // G.PosDef}}
    {xStar : EuclideanSpace ℝ (Fin (n : ℕ))} {δ : ℝ} {L : NNRealˣ} {A : ℕ → ℝ}
    {x0 : EuclideanSpace ℝ (Fin (n : ℕ))}
    {xTilde : ℕ → EuclideanSpace ℝ (Fin (n : ℕ))}
    (_ : 0 < δ)
    (_ :
      ∀ k : ℕ,
        (1 - δ) * f̂ (xTilde (k + 1)) ≤
          f̂ xStar + (‖x0 - xStar‖[G0] ^ (2 : ℕ)) / (2 * A (k + 1)))
    (_ :
      ∀ k : ℕ,
        ((n : ℝ) / ((L : ℝ) ^ (2 : ℕ))) *
            (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1) ≤
          A (k + 1))
    (k : ℕ),
      (1 - δ) * f̂ (xTilde (k + 1)) ≤
      f̂ xStar +
        (((L : ℝ) ^ (2 : ℕ)) * ‖x0 - xStar‖[G0] ^ (2 : ℕ)) /
          (2 * (n : ℝ) * (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1)))
