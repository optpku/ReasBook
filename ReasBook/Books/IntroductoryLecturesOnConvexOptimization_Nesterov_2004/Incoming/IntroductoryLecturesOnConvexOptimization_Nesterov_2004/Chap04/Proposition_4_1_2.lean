/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_1_5
import ReasLib.Optimization.Algorithms.RegularizedNewton.Descent

universe u

/- Proposition 4.1.2 lies in the cubic-regularization monotonicity domain.

Relevant declarations:
* `Antitone` and `antitone_nat_of_succ_le` from mathlib;
* `antitone_nat_iff_succ_le` in `Chap01/Definition_1_4_1`;
* `RelaxedRegularizedNewtonIteration` in `RegularizedNewton.Trajectory`, which owns the
  iterate sequence, regularization sequence, and update law;
* `RegularizedNewton.acceptingParameters` and
  `RegularizedNewton.mem_acceptingParameters_iff` in `RegularizedNewton.Acceptance`, the canonical
  acceptance predicate at a fixed iterate.

Best owner abstraction:
* source-facing: the monotonicity statement for a relaxed regularized Newton trajectory;
* core/canonical: `Antitone (fun k ↦ f (method k))`;
* bridge/view: the successor-step inequality `f (method (k + 1)) ≤ f (method k)`.

Primitive data:
* a relaxed regularized Newton trajectory `method`;
* the accepted-step membership
  `M_k ∈ RegularizedNewton.acceptingParameters f stepMap modelValue x_k`;
* the on-trajectory underestimator inequality `\tilde f_{M_k}(x_k) ≤ f(x_k)`.

Derived API:
* the one-step decrease `f (method (k + 1)) ≤ f (method k)`;
* the antitone objective-value sequence.

Both descent statements use the iterate sequence, regularization sequence, and update law
carried by `RelaxedRegularizedNewtonIteration`. -/

open RegularizedNewton

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Proposition_4_1_2.lean
Proposition 4.1.2 gives the successor inequality for objective values along a relaxed
regularized Newton trajectory when every step passes the acceptance test and every
visited model value underestimates the objective at the current iterate. -/
#check (_root_.RelaxedRegularizedNewtonIteration.objectiveSuccLeOfAccepting :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ} {L : ℝ}
    (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_haccept : ∀ k : ℕ,
      method.regularization k ∈ acceptingParameters f stepMap modelValue (method k))
    (_modelValue_le_objective : ∀ k : ℕ,
      modelValue (method.regularization k) (method k) ≤ f (method k))
    (k : ℕ),
    f (method (k + 1)) ≤ f (method k))

#check (_root_.RelaxedRegularizedNewtonIteration.objectiveAntitoneOfAccepting :
  ∀ {X : Type u} {f : X → ℝ} {stepMap : ℝ → X → X} {modelValue : ℝ → X → ℝ} {L : ℝ}
    (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_haccept : ∀ k : ℕ,
      method.regularization k ∈ acceptingParameters f stepMap modelValue (method k))
    (_modelValue_le_objective : ∀ k : ℕ,
      modelValue (method.regularization k) (method k) ≤ f (method k)),
    Antitone (fun k ↦ f (method k)))
