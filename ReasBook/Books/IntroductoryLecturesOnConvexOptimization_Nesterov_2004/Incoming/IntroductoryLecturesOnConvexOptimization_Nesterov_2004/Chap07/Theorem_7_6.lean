/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Algorithm_7_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_29

import ReasLib.Analysis.Convex.Ellipsoid.Volume
import ReasLib.Optimization.Algorithms.CentralSymmetricRounding.Bounds

open Matrix MeasureTheory
open scoped EllipsoidNotation

/- Theorem 7.6 lies in Chapter 7's centrally symmetric ellipsoid-rounding / stopping-index domain.

Sampled owner-style declarations:
- `CentralSymmetricRoundingMethod.stoppingCriterion` and
  `CentralSymmetricRoundingMethod.stoppingIndex` in `Algorithm_7_5`, the canonical first-hit
  stopping API for Algorithm 7.5;
- `CentralSymmetricRoundingMethod.threshold_lt_radius_of_lt_stoppingIndex` in `Algorithm_7_5`,
  the owner-level continuation inequality `γ √n < rₖ` before the first stopping index;
- `IsBetaRounding` in `Definition_7_27` and `IsInitialApproximation` in `Definition_7_29`, the
  chapter owners for centered initial ellipsoid data.

Best owner abstraction:
- source-facing: the iteration bound for the actual Algorithm 7.5 run, measured at its canonical
  first stopping index;
- core/canonical: `CentralSymmetricRoundingMethod`, its stopping API, and the centered
  ellipsoid-rounding owner `IsBetaRounding`;
- bridge/view: theorem-level invariance and log-determinant growth hypotheses attached only to
  genuinely continuing steps.

Primitive data:
- the centrally symmetric rounding method itself;
- the canonical termination witness for that method;
- the initial outer radius `R` appearing in the centered rounding datum.

Derived API:
- the stopping index `method.stoppingIndex hTerminate`;
- the continuation inequality `γ √n < rₖ` before stopping;
- the initial centered rounding data packaged by `IsBetaRounding`;
- the lower bound `1 ≤ R`, derived internally from the initial rounding data together with
  `method.one_le_dim`;
- the determinant-growth lower bound used in the complexity estimate.

The previous statement was organized around an arbitrary `N` and separate proof-bridge hypotheses
for `σₖ` and `log det`. This refinement moves the main theorem back to the owner layer of
Algorithm 7.5: the bound is stated for the canonical first stopping index. The continuation
inequality supplies a lower bound on `σₖ` in the analysis. The initial rounding datum packages
the containment hypotheses and implies `1 ≤ R`. The proof telescopes the assumed log-determinant
gain and bounds the total growth by comparing the terminal unit ellipsoid with the initial outer
ellipsoid.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Theorem_7_6.lean
Theorem 7.6 bounds the first stopping index for a centrally symmetric rounding run.
The post-update unit ellipsoids remain in the body and the logarithmic determinant
gain is an explicit hypothesis at every step before stopping. -/
#check (_root_.CentralSymmetricRoundingMethod.stoppingIndex_le :
    ∀ {n : ℕ} (method : CentralSymmetricRoundingMethod n)
    (hTerminate : method.Terminates)
    {R : ℝ}
    (hInitial : IsBetaRounding (method.body : Set (EuclideanSpace ℝ (Fin n)))
      R (method 0) 0)
    (hinner :
      ∀ k : ℕ, k < method.stoppingIndex hTerminate →
        W[1]((method (k + 1))) ⊆ (method.body : Set (EuclideanSpace ℝ (Fin n))))
    (hlogDet :
      ∀ k : ℕ, k < method.stoppingIndex hTerminate →
        Real.log (Matrix.det (method (k + 1))) ≥
          Real.log (Matrix.det (method k)) +
            (2 * Real.log method.gamma -
              (method.gamma ^ (2 : ℕ) - 1) / method.gamma ^ (2 : ℕ))),
    (method.stoppingIndex hTerminate : ℝ) ≤
      2 * (n : ℝ) * method.gamma ^ (2 : ℕ) / (method.gamma - 1) ^ (2 : ℕ) * Real.log R)

#check (_root_.CentralSymmetricRoundingMethod.logdet_growth_lower_bound_upto :
    ∀ {n : ℕ} (method : CentralSymmetricRoundingMethod n)
    {T : ℕ} {c : ℝ}
    (hstep :
      ∀ k : ℕ, k < T →
        c ≤ Real.log (Matrix.det (method (k + 1))) -
          Real.log (Matrix.det (method k))),
    c * (T : ℝ) ≤
      Real.log (Matrix.det (method T)) - Real.log (Matrix.det (method 0)))

#check (_root_.CentralSymmetricRoundingMethod.unit_ellipsoid_subset_at_stoppingIndex :
    ∀ {n : ℕ} (method : CentralSymmetricRoundingMethod n)
    (hTerminate : method.Terminates)
    {R : ℝ}
    (hInitial : IsBetaRounding (method.body : Set (EuclideanSpace ℝ (Fin n)))
      R (method 0) 0)
    (hinner :
      ∀ k : ℕ, k < method.stoppingIndex hTerminate →
        W[1]((method (k + 1))) ⊆ (method.body : Set (EuclideanSpace ℝ (Fin n)))),
    W[1]((method (method.stoppingIndex hTerminate))) ⊆ (method.body : Set (EuclideanSpace ℝ (Fin n))))

#check (_root_.centeredMatrixEllipsoid_volume_toReal :
    ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) {r : ℝ}, 0 ≤ r →
      (volume (W[r](G))).toReal =
        Real.sqrt G.det * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal)

#check (_root_.CentralSymmetricRoundingMethod.terminal_logdet_upper_bound_of_rounding_containment :
    ∀ {n : ℕ} (method : CentralSymmetricRoundingMethod n)
    {R : ℝ} {T : ℕ}
    (hInitial : IsBetaRounding (method.body : Set (EuclideanSpace ℝ (Fin n)))
      R (method 0) 0)
    (hFinal : W[1]((method T)) ⊆ (method.body : Set (EuclideanSpace ℝ (Fin n)))),
    Real.log (Matrix.det (method T)) - Real.log (Matrix.det (method 0)) ≤
      2 * (n : ℝ) * Real.log R)

#check (_root_.CentralSymmetricRoundingMethod.gamma_step_gain_lower_bound :
    ∀ {γ : ℝ} (hγ : 1 < γ),
    (γ - 1) ^ (2 : ℕ) / γ ^ (2 : ℕ) ≤
      2 * Real.log γ - (γ ^ (2 : ℕ) - 1) / γ ^ (2 : ℕ))
