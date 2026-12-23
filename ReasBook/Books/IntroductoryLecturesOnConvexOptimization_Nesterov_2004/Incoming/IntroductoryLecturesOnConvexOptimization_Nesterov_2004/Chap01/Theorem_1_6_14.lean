/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_6
import ReasLib.Optimization.Algorithms.GradientDescent.LocalRadius

/- The affine factors `a_k(t)` and `b_k(t)` determine the one-step bound through their
maximum. For `0 < μ ≤ L` and a positive unit `M : NNRealˣ`, a nonnegative radius sequence
starting in `(0, ρ)` stays strictly below `ρ = 2 * μ / M` under the one-step estimate and
minimizing schedule. Every minimizing step equals `2 / (L + μ)`.

At this step the radius satisfies a quadratic upper recurrence. In the scaled radii
`a_k = (M / (L + μ)) r_k` it takes the form `a_{k+1} ≤ (1 - q + a_k) a_k` with
`q = 2 * μ / (L + μ)`. The gap ratio `g_k = r_k / (ρ - r_k)` contracts by
`1 / (1 + q)` per step, giving a geometric upper bound with coefficient `g_0`.

The recurrence permits a radius to reach zero. The reciprocal-gap estimate (1.2.31)
assumes positivity at every index and uses the identity `ρ / r_k - 1 = 1 / g_k`.
The two scaled-radius bounds (1.2.32) require only nonnegativity of the later radii.
The fractional bound follows by applying `a_k = q * g_k / (1 + g_k)` to the geometric
gap bound. Dropping the nonnegative `r_0` term in the denominator gives the geometric
scaled-radius bound. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Theorem_1_6_14.lean: reciprocal-gap estimate (1.2.31). -/
#check (_root_.GradientDescent.LocalRadius.reciprocalGap_lower_bound :
  ∀ {r h : ℕ → ℝ} {μ L : ℝ} {M : NNRealˣ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hr0 : 0 < r 0 ∧ r 0 < (2 * μ / (M : ℝ)))
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hopt : ∀ k : ℕ, IsMinOn
      (fun t ↦ max (1 - t * (μ - (M : ℝ) * r k / 2)) (t * (L + (M : ℝ) * r k / 2) - 1))
      (Set.Ioi (0 : ℝ)) (h k))
    (hrec : ∀ k : ℕ, r (k + 1) ≤
      max (1 - (h k) * (μ - (M : ℝ) * r k / 2)) ((h k) * (L + (M : ℝ) * r k / 2) - 1) * r k)
    (hr_pos : ∀ k : ℕ, 0 < r k)
    (k : ℕ),
    (2 * μ / (M : ℝ)) / r k - 1 ≥ (1 + (2 * μ / (L + μ))) ^ k * ((2 * μ / (M : ℝ)) / r 0 - 1))

#check (_root_.GradientDescent.LocalRadius.radius :
  ℝ → NNRealˣ → ℝ)

#check (_root_.GradientDescent.LocalRadius.radius_def :
  ∀ (μ : ℝ) (M : NNRealˣ), GradientDescent.LocalRadius.radius μ M = 2 * μ / (M : ℝ))

#check (_root_.GradientDescent.LocalRadius.stepFactor :
  ℝ → ℝ → NNRealˣ → ℝ → ℝ → ℝ)

#check (_root_.GradientDescent.LocalRadius.scaledRadius :
  ℝ → ℝ → NNRealˣ → ℝ → ℝ)

#check (_root_.GradientDescent.LocalRadius.gapRatio :
  ℝ → NNRealˣ → ℝ → ℝ)

#check (_root_.GradientDescent.LocalRadius.stepFactor_at_optimalStep :
  ∀ {r : ℕ → ℝ} {μ L : ℝ} {M : NNRealˣ}
    (hLμ : 0 < L + μ) (k : ℕ),
    max (1 - (2 / (L + μ)) * (μ - (M : ℝ) * r k / 2)) ((2 / (L + μ)) * (L + (M : ℝ) * r k / 2) - 1) = ((L - μ) + (M : ℝ) * r k) / (L + μ))

#check (_root_.GradientDescent.LocalRadius.optimalStep_eq :
  ∀ {r : ℕ → ℝ} {μ L : ℝ} {M : NNRealˣ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {k : ℕ} {hStar : ℝ}
    (hrk_nonneg : 0 ≤ r k) (hrk_lt : r k < (2 * μ / (M : ℝ)))
    (hopt : IsMinOn
      (fun t ↦ max (1 - t * (μ - (M : ℝ) * r k / 2)) (t * (L + (M : ℝ) * r k / 2) - 1))
      (Set.Ioi (0 : ℝ)) hStar),
    hStar = (2 / (L + μ)))

#check (_root_.GradientDescent.LocalRadius.radius_recurrence_of_step_eq :
  ∀ {r h : ℕ → ℝ} {μ L : ℝ} {M : NNRealˣ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hstep : ∀ k : ℕ, h k = (2 / (L + μ)))
    (hrec : ∀ k : ℕ, r (k + 1) ≤
      max (1 - (h k) * (μ - (M : ℝ) * r k / 2)) ((h k) * (L + (M : ℝ) * r k / 2) - 1) * r k)
    (k : ℕ),
    r (k + 1) ≤ ((L - μ) * r k + (M : ℝ) * r k ^ (2 : ℕ)) / (L + μ))

#check (_root_.GradientDescent.LocalRadius.scaledRadius_recurrence_of_step_eq :
  ∀ {r h : ℕ → ℝ} {μ L : ℝ} {M : NNRealˣ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hstep : ∀ k : ℕ, h k = (2 / (L + μ)))
    (hrec : ∀ k : ℕ, r (k + 1) ≤
      max (1 - (h k) * (μ - (M : ℝ) * r k / 2)) ((h k) * (L + (M : ℝ) * r k / 2) - 1) * r k)
    (k : ℕ),
    (((M : ℝ) / (L + μ)) * r (k + 1)) ≤ (1 - (2 * μ / (L + μ)) + (((M : ℝ) / (L + μ)) * r k)) * (((M : ℝ) / (L + μ)) * r k))

#check (_root_.GradientDescent.LocalRadius.step_eq_and_radius_lt :
  ∀ {r h : ℕ → ℝ} {μ L : ℝ} {M : NNRealˣ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hr0 : 0 < r 0 ∧ r 0 < (2 * μ / (M : ℝ)))
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hopt : ∀ k : ℕ, IsMinOn
      (fun t ↦ max (1 - t * (μ - (M : ℝ) * r k / 2)) (t * (L + (M : ℝ) * r k / 2) - 1))
      (Set.Ioi (0 : ℝ)) (h k))
    (hrec : ∀ k : ℕ, r (k + 1) ≤
      max (1 - (h k) * (μ - (M : ℝ) * r k / 2)) ((h k) * (L + (M : ℝ) * r k / 2) - 1) * r k)
    (k : ℕ),
    h k = (2 / (L + μ)) ∧ r k < (2 * μ / (M : ℝ)))

#check (_root_.GradientDescent.LocalRadius.gapRatio_step_bound :
  ∀ {r h : ℕ → ℝ} {μ L : ℝ} {M : NNRealˣ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hr0 : 0 < r 0 ∧ r 0 < (2 * μ / (M : ℝ)))
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hopt : ∀ k : ℕ, IsMinOn
      (fun t ↦ max (1 - t * (μ - (M : ℝ) * r k / 2)) (t * (L + (M : ℝ) * r k / 2) - 1))
      (Set.Ioi (0 : ℝ)) (h k))
    (hrec : ∀ k : ℕ, r (k + 1) ≤
      max (1 - (h k) * (μ - (M : ℝ) * r k / 2)) ((h k) * (L + (M : ℝ) * r k / 2) - 1) * r k)
    (k : ℕ),
    (r (k + 1) / ((2 * μ / (M : ℝ)) - r (k + 1))) ≤ (r k / ((2 * μ / (M : ℝ)) - r k)) / (1 + (2 * μ / (L + μ))))

#check (_root_.GradientDescent.LocalRadius.gapRatio_hasGeometricRate :
  ∀ {r h : ℕ → ℝ} {μ L : ℝ} {M : NNRealˣ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hr0 : 0 < r 0 ∧ r 0 < (2 * μ / (M : ℝ)))
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hopt : ∀ k : ℕ, IsMinOn
      (fun t ↦ max (1 - t * (μ - (M : ℝ) * r k / 2)) (t * (L + (M : ℝ) * r k / 2) - 1))
      (Set.Ioi (0 : ℝ)) (h k))
    (hrec : ∀ k : ℕ, r (k + 1) ≤
      max (1 - (h k) * (μ - (M : ℝ) * r k / 2)) ((h k) * (L + (M : ℝ) * r k / 2) - 1) * r k),
    HasGeometricRateOfConvergence (fun j ↦ r j / ((2 * μ / (M : ℝ)) - r j)) ((2 * μ / (L + μ)) / (1 + (2 * μ / (L + μ)))) ((r 0 / ((2 * μ / (M : ℝ)) - r 0))))

#check (_root_.GradientDescent.LocalRadius.scaledRadius_le_fraction :
  ∀ {r h : ℕ → ℝ} {μ L : ℝ} {M : NNRealˣ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hr0 : 0 < r 0 ∧ r 0 < (2 * μ / (M : ℝ)))
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hopt : ∀ k : ℕ, IsMinOn
      (fun t ↦ max (1 - t * (μ - (M : ℝ) * r k / 2)) (t * (L + (M : ℝ) * r k / 2) - 1))
      (Set.Ioi (0 : ℝ)) (h k))
    (hrec : ∀ k : ℕ, r (k + 1) ≤
      max (1 - (h k) * (μ - (M : ℝ) * r k / 2)) ((h k) * (L + (M : ℝ) * r k / 2) - 1) * r k)
    (k : ℕ),
    (((M : ℝ) / (L + μ)) * r k) ≤ ((2 * μ / (L + μ)) * r 0) / (r 0 + (1 + (2 * μ / (L + μ))) ^ k * ((2 * μ / (M : ℝ)) - r 0)))

#check (_root_.GradientDescent.LocalRadius.scaledRadius_le_geometric :
  ∀ {r h : ℕ → ℝ} {μ L : ℝ} {M : NNRealˣ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hr0 : 0 < r 0 ∧ r 0 < (2 * μ / (M : ℝ)))
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hopt : ∀ k : ℕ, IsMinOn
      (fun t ↦ max (1 - t * (μ - (M : ℝ) * r k / 2)) (t * (L + (M : ℝ) * r k / 2) - 1))
      (Set.Ioi (0 : ℝ)) (h k))
    (hrec : ∀ k : ℕ, r (k + 1) ≤
      max (1 - (h k) * (μ - (M : ℝ) * r k / 2)) ((h k) * (L + (M : ℝ) * r k / 2) - 1) * r k)
    (k : ℕ),
    (((M : ℝ) / (L + μ)) * r k) ≤ (((2 * μ / (L + μ)) * r 0) / ((2 * μ / (M : ℝ)) - r 0)) * (1 / (1 + (2 * μ / (L + μ)))) ^ k)
