/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Optimality.MixedAccuracy

universe u

/- Definition 7.89 lies in Chapter 7's scalar mixed-accuracy / approximate-solution domain.

Sampled owner-style declarations:
- `IsApproximateSolution` in `Chap03/Definition_3_34`, the scalar objective-gap owner relative to a
  chosen minimizer;
- `IsRelativeAccuracy` in `Chap07/Definition_7_1`, the chapter owner for pure relative accuracy;
- `IsMixedApproximateSolution` in `Chap07/Definition_7_90`, the direct downstream optimization
  notion that should derive its scalar accuracy data from this file instead of re-packaging it.

Best owner abstraction:
- source-facing: the scalar mixed `(ε, δ)`-accuracy relation between `hatf xBar` and `hatf xStar`;
- core/canonical: a direct `Prop` on `hatf`, `xStar`, `ε`, `δ`, and `xBar`;
- bridge/view: the constrained mixed-approximate-solution predicate in Definition 7.90.

Primitive data:
- the objective `hatf`;
- the reference point `xStar`;
- the accuracy parameters `ε` and `δ`;
- the comparison point `xBar`.

Derived API:
- the projection theorems `HasMixedAccuracy.epsilon_pos`,
  `HasMixedAccuracy.delta_mem_Ioo`, and `HasMixedAccuracy.mixed_accuracy_bound`;
- the expansion theorem `hasMixedAccuracy_iff`.

The previous version packaged three scalar inequalities as a typeclass and then re-exposed the
same conjunction through `Fact`. Those inequalities are already the full mathematical content, so
the owner surface should be the direct `Prop`, matching the chapter style for scalar
approximate-solution notions. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_89.lean
Definition 7.89. The point `xBar` has mixed `(ε, δ)`-accuracy for the objective `hatf` with
respect to the reference point `xStar` when `ε > 0`, `δ ∈ (0, 1)`, and
`(1 - δ) * hatf xBar ≤ hatf xStar + ε`. -/
#check (@_root_.HasMixedAccuracy : {Q : Type u} → (Q → ℝ) → Q → ℝ → ℝ → Q → Prop)

#check (@_root_.HasMixedAccuracy.epsilon_pos :
  ∀ {Q : Type u} {hatf : Q → ℝ} {xStar xBar : Q} {ε δ : ℝ},
    HasMixedAccuracy hatf xStar ε δ xBar → 0 < ε)

#check (@_root_.HasMixedAccuracy.delta_mem_Ioo :
  ∀ {Q : Type u} {hatf : Q → ℝ} {xStar xBar : Q} {ε δ : ℝ},
    HasMixedAccuracy hatf xStar ε δ xBar → δ ∈ Set.Ioo (0 : ℝ) 1)

#check (@_root_.HasMixedAccuracy.mixed_accuracy_bound :
  ∀ {Q : Type u} {hatf : Q → ℝ} {xStar xBar : Q} {ε δ : ℝ},
    HasMixedAccuracy hatf xStar ε δ xBar → (1 - δ) * hatf xBar ≤ hatf xStar + ε)

#check (@_root_.hasMixedAccuracy_iff :
  ∀ {Q : Type u} (hatf : Q → ℝ) (xStar : Q) (ε δ : ℝ) (xBar : Q),
    HasMixedAccuracy hatf xStar ε δ xBar ↔
      0 < ε ∧ δ ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 - δ) * hatf xBar ≤ hatf xStar + ε)
