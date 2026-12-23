/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.QuasiNewton.IterationBounds

-- Declarations for this item will be appended below by the statement pipeline.

/- Definition 7.91 is a check-only item in the chapter's mixed-accuracy / iteration-bound domain.

Mandatory domain-style sampling before refinement:
- `QuasiNewton.mixedAccuracyIterationBound` in `ReasLib.Optimization.QuasiNewton.IterationBounds`, the logarithmic mixed-accuracy iteration budget;
- `QuasiNewton.mixedAccuracyIterationBound_def` in `ReasLib.Optimization.QuasiNewton.IterationBounds`, the defining formula bridge
  for that owner;
- `QuasiNewton.mixedAccuracyUniformBound` in `ReasLib.Optimization.QuasiNewton.IterationBounds`, the companion
  dimension-free comparison bound in the same domain;
- `quasiNewton_bestPoint_relative_accuracy_of_iterationBound` in `Chap07/Proposition_7_39`, the
  downstream theorem that uses the same logarithmic budget shape as a sufficient iteration lower
  bound.

Best owner abstraction:
- source-facing: Definition 7.91's textbook quantity `N_n(ε, δ)` for the quasi-Newton mixed
  accuracy budget;
- core/canonical: the shared owner `QuasiNewton.mixedAccuracyIterationBound`;
- bridge/view: `QuasiNewton.mixedAccuracyIterationBound_def`.

Primitive data:
- the dimension `n : ℕ+`;
- the subgradient bound `L : ℝ`;
- the distance bound `R : ℝ`;
- the accuracy parameters `ε δ : ℝ`.

Derived API:
- the logarithmic expansion theorem `QuasiNewton.mixedAccuracyIterationBound_def`;
- the dimension-free comparison bound `QuasiNewton.mixedAccuracyUniformBound`;
- the strict comparison theorem
  `QuasiNewton.mixedAccuracyIterationBound_lt_uniformBound`.

Source/core/bridge triage:
- source-facing: the named textbook iteration budget `N_n(ε, δ)`;
- core/canonical: `QuasiNewton.mixedAccuracyIterationBound`;
- bridge/view: the expansion theorem checked below.

An earlier version duplicated the logarithmic quantity from Proposition 7.38 under the name
`quasiNewtonMixedAccuracyIterationBound`. That wrapper carried no additional mathematics, so this
refinement removes it and reuses the existing owner directly.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_91.lean
Definition 7.91 names the mixed-accuracy iteration budget `N_n(ε, δ)`. -/
#check (_root_.QuasiNewton.mixedAccuracyIterationBound : ℕ+ → ℝ → ℝ → ℝ → ℝ → ℝ)

/- The textbook logarithmic formula is given by the canonical expansion theorem. -/
#check (_root_.QuasiNewton.mixedAccuracyIterationBound_def :
  ∀ (n : ℕ+) (L R ε δ : ℝ),
    _root_.QuasiNewton.mixedAccuracyIterationBound n L R ε δ =
      (n : ℝ) / δ * Real.log (1 + (L ^ (2 : ℕ) * R ^ (2 : ℕ)) / (2 * (n : ℝ) * ε)))
