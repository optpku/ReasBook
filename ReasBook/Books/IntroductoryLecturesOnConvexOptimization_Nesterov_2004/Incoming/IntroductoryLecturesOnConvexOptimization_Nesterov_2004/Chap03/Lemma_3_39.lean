/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.LevelMethod.GeometricRate

/-
Lemma 3.39 lies in the complete-data level-method geometric-decay domain.

Sampled owner-style declarations:
- `LevelMethod.selected_exact_value_le_geometric_bound` in
  `ReasLib/Optimization/Algorithms/LevelMethod/GeometricRate.lean`, the geometric upper bound
  also checked in `Lemma_3_3_7.lean`;
- `HasGeometricRateOfConvergence` in `ReasLib/Analysis/Convergence/GeometricRate.lean`, the scalar owner predicate
  for geometric decay;
- `HasGeometricRateOfConvergence.of_step_bound` in that same scalar module, the canonical
  one-step-to-geometric bridge used throughout the project;
- `constrainedMinimizationInternalGap_hasGeometricRateOfConvergence` in
  `Chap02/Proposition_2_30.lean`, the chapter style example of exposing the source-facing theorem
  through that scalar owner abstraction.

Best owner abstraction:
- source-facing owner for this exact statement:
  `LevelMethod.selected_exact_value_le_geometric_bound`;
- core/canonical owner beneath it: `HasGeometricRateOfConvergence`.

Primitive data:
- the scalar sequences `t` and `j`;
- the exact and estimated value families;
- the comparison and initialization hypotheses. The step-size hypotheses are redundant for
  the geometric upper bound.

Derived API:
- the geometric upper bound for the selected exact values.

Source/core/bridge triage:
- source-facing: Lemma 3.39 itself, stated in the complete-data `exactValue` / `estimatedValue`
  notation;
- core/canonical: `HasGeometricRateOfConvergence` and `of_step_bound`;
- bridge/view: the earlier chapter theorem from `Lemma_3_3_7`, whose parameter name `ε` is only a
  binder-name variation of the present source notation `α`, and whose public header already drops
  the redundant textbook-side hypotheses.
-/

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_39.lean
Lemma 3.39. The complete-data comparisons give the pointwise geometric upper bound for the
selected exact values.
-/
#check (_root_.LevelMethod.selected_exact_value_le_geometric_bound :
  ∀ {χ : Type u} {ι : Type v} {ε tStar : ℝ} {X : χ} {t : ℕ → ℝ} {j : ℕ → ι}
    {exactValue estimatedValue : ι → χ → ℝ → ℝ}
    (hε : ε < 1)
    (hestimated_ge :
      ∀ k : ℕ,
        estimatedValue (j k) X (t k) ≥ (1 - ε) * exactValue (j k) X (t k))
    (hestimated_prev_ge_two_curr :
      ∀ k : ℕ,
        estimatedValue (j (k + 1)) X (t k) ≥
          2 * estimatedValue (j (k + 1)) X (t (k + 1)))
    (hexact_prev_ge_estimated_prev :
      ∀ k : ℕ,
        exactValue (j k) X (t k) ≥ estimatedValue (j (k + 1)) X (t k))
    (hestimated0_le_gap :
      estimatedValue (j 0) X (t 0) ≤ t 0 - tStar)
    (k : ℕ),
    exactValue (j k) X (t k) ≤
      ((t 0 - tStar) / (1 - ε)) * ((1 / (2 * (1 - ε))) ^ k))
