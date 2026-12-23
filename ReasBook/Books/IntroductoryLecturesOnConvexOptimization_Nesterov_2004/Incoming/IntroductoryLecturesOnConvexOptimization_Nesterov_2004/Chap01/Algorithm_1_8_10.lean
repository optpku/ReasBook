/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.Gradient.Basic
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_8_11
import Incoming.ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Example_2_57

import ReasLib.Optimization.QuasiNewton.VariableMetric

open scoped Gradient

/-
Algorithm 1.8.10 lies in the variable-metric / quasi-Newton recursion domain on Euclidean space.

Primary domain:
* variable-metric first-order optimization methods on `ℝⁿ`

Sampled owner-style declarations:
* `gradientMethod` in `Algorithm_1_6_1.lean`, the chapter owner of the basic gradient trajectory
* `DampedNewton.orbitPoint` and `DampedNewton.Method` in `Algorithm_1_7_2.lean`, where the
  canonical recursive orbit is public and the method structure is a hypothesis-bearing bridge
* `nonlinearConjugateGradientState` in `Algorithm_1_9_9.lean`, whose public recursive state owns
  the iterate/search-direction family and whose method structure is derived from it
* `Matrix.toEuclideanLin` in `Definition_1_8_11.lean`, the canonical matrix action used by the
  variable-metric update

Best owner abstraction:
* the recursive state `VariableMetric.state`

Primitive data:
* the step-size schedule `hₖ`
* the objective `f`
* the initial point `x₀`
* the quasi-Newton update rule generating `Hₖ₊₁` from `k`, `xₖ`, `xₖ₊₁`, `∇ f(xₖ)`,
  `∇ f(xₖ₊₁)`, and `Hₖ`

Derived API:
* the iterate sequence `xₖ = VariableMetric.iterates ...`
* the inverse-metric sequence `Hₖ = VariableMetric.inverseMetrics ...`
* `VariableMetricMethod`, which adds genuine-gradient, step-size-positivity, and positive-
  definiteness hypotheses to the public recursion
* the derived metric sequence `Gₖ = Hₖ⁻¹`, the search direction, and the unit-step quasi-Newton
  specialization

Source/core/bridge triage:
* source-facing: `VariableMetric.state`, `VariableMetric.iterates`, and
  `VariableMetric.inverseMetrics`
* core/canonical: the matrix action `Matrix.toEuclideanLin`
* bridge/view: `VariableMetricMethod`

Because mathlib's `∇ f` is totalized, the source-facing textbook method should still record
genuine gradient data along the method trajectory. The public recursive owner therefore stays
separate from the bridge structure `VariableMetricMethod`, which records iterate-wise
`HasGradientAt f (∇ f (xₖ)) xₖ`, positive step sizes, and positive-definite inverse metrics for
the canonical update-generated sequences.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Algorithm_1_8_10.lean
The coupled variable-metric recurrence. -/
#check (_root_.VariableMetric.state :
  ∀ {n : ℕ}, (ℕ → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) →
    (ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) →
    ℕ → EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ)

#check (_root_.VariableMetric.iterates :
  ∀ {n : ℕ}, (ℕ → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) →
    (ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) →
    ℕ → EuclideanSpace ℝ (Fin n))

#check (_root_.VariableMetric.inverseMetrics :
  ∀ {n : ℕ}, (ℕ → ℝ) → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) →
    (ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) →
    ℕ → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.VariableMetric.iterates_zero :
  ∀ {n : ℕ} (stepSize : ℕ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (update : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ),
    VariableMetric.iterates stepSize f x0 update 0 = x0)

#check (_root_.VariableMetric.inverseMetrics_zero :
  ∀ {n : ℕ} (stepSize : ℕ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (update : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ),
    VariableMetric.inverseMetrics stepSize f x0 update 0 = 1)

#check (_root_.VariableMetric.iterates_succ :
  ∀ {n : ℕ} (stepSize : ℕ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (update : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ),
    VariableMetric.iterates stepSize f x0 update (k + 1) =
      VariableMetric.iterates stepSize f x0 update k -
        stepSize k •
          (VariableMetric.inverseMetrics stepSize f x0 update k).toEuclideanLin
            (∇ f (VariableMetric.iterates stepSize f x0 update k)))

#check (_root_.VariableMetric.inverseMetrics_succ :
  ∀ {n : ℕ} (stepSize : ℕ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (update : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ),
    VariableMetric.inverseMetrics stepSize f x0 update (k + 1) =
      update k
        (VariableMetric.iterates stepSize f x0 update k)
        (VariableMetric.iterates stepSize f x0 update (k + 1))
        (∇ f (VariableMetric.iterates stepSize f x0 update k))
        (∇ f (VariableMetric.iterates stepSize f x0 update (k + 1)))
        (VariableMetric.inverseMetrics stepSize f x0 update k))

#check (_root_.VariableMetricMethod :
  ∀ {n : ℕ}, (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → Type)

#check (_root_.VariableMetricMethod.x :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)},
    VariableMetricMethod f x0 → ℕ → EuclideanSpace ℝ (Fin n))

#check (_root_.VariableMetricMethod.inverseMetric :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)},
    VariableMetricMethod f x0 → ℕ → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.VariableMetricMethod.x_zero :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0),
    method.x 0 = x0)

#check (_root_.VariableMetricMethod.inverseMetric_zero :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0),
    method.inverseMetric 0 = 1)

#check (_root_.VariableMetricMethod.hasGradientAt_iterate :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ),
    HasGradientAt f (∇ f (method.x k)) (method.x k))

#check (_root_.VariableMetricMethod.differentiableAt_iterate :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ),
    DifferentiableAt ℝ f (method.x k))

#check (_root_.VariableMetricMethod.x_succ :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ),
    method.x (k + 1) =
      method.x k -
        method.stepSize k • (method.inverseMetric k).toEuclideanLin (∇ f (method.x k)))

#check (_root_.VariableMetricMethod.inverseMetric_succ :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ),
    method.inverseMetric (k + 1) =
      method.update k
        (method.x k)
        (method.x (k + 1))
        (∇ f (method.x k))
        (∇ f (method.x (k + 1)))
        (method.inverseMetric k))

#check (_root_.VariableMetricMethod.metric :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)},
    VariableMetricMethod f x0 → ℕ → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.VariableMetricMethod.metric_posDef :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ),
    (method.metric k).PosDef)

#check (_root_.VariableMetricMethod.metric_inv_eq_inverseMetric :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ),
    (method.metric k)⁻¹ = method.inverseMetric k)

#check (_root_.VariableMetricMethod.metric_zero :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0),
    method.metric 0 = 1)

#check (_root_.VariableMetricMethod.x_succ_eq_sub_metric_inv_gradient :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0),
    method.stepSize = 1 → ∀ (k : ℕ),
    method.x (k + 1) =
      method.x k -
        ((method.metric k)⁻¹).toEuclideanLin (∇ f (method.x k)))

#check (_root_.VariableMetricMethod.searchDirection :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)},
    VariableMetricMethod f x0 → ℕ → EuclideanSpace ℝ (Fin n))

#check (_root_.VariableMetricMethod.x_succ_eq_sub_stepSize_smul_searchDirection :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (method : VariableMetricMethod f x0) (k : ℕ),
    method.x (k + 1) = method.x k - method.stepSize k • method.searchDirection k)
