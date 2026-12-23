/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.Subgradient.DualAveraging

open scoped BigOperators

universe u

/- Algorithm 7.13 lies in the chapter's primal prox-linear maximization domain.

Sampled owner-style declarations:
- `linearOptimizationOracleObjective` in `Chap06/Theorem_6_11`, the chapter owner of affine-plus-
  regularizer objectives on a feasible subtype;
- `IsProximalLinearMaximizationOracle` in `Chap07/Definition_7_47`, the chapter owner of
  prox-linear maximization over a feasible set;
- mathlib `IsMaxOn`, the canonical maximizer owner used throughout nearby Chapter 7 files;
- `InnerProductSpace.toDualMap`, the canonical bridge from a primal vector to the corresponding
  linear functional on a real inner-product space.

Best owner abstraction:
- source-facing: the textbook stage objective from Algorithm 7.13;
- core/canonical: the stage payoff given by a linear functional minus a scaled prox term;
- bridge/view: the additive history-dependent offset recovering the displayed textbook formula.

Primitive data:
- the prescribed subgradient sequence, prox function, positive parameters `M` and `v` encoded by
  `NNRealˣ`, and
  initial point `x₀`;
- the iterate sequence `x₀, x₁, x₂, ...`;
- stagewise maximization of the canonical prox-linear payoff.

Derived API:
- the averaged stage linear functional;
- the stage prox weight;
- the history-dependent scalar offset in the textbook formula;
- maximization of the displayed source objective, obtained from the payoff by adding a constant.

The previous version stored iterate feasibility as primitive data and encoded the successor
optimality condition through `IsGreatest` on the image of the objective over `P₀`. In this domain,
the canonical owner is `IsMaxOn`, but mathlib's `IsMaxOn` does not itself record feasibility.
This refinement therefore keeps the textbook objective as a source-facing bridge, stores the
trajectory itself in the feasible subtype `P₀`, and packages the successor optimality statements
with their feasibility data rather than splitting those facts across separate fields. It also
keeps the positive algorithm parameters on the project-standard positive-real owner `NNRealˣ`
instead of carrying separate positivity proof fields.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Algorithm_7_13.lean
In Algorithm 7.13, the primal iterates stay in `P0`, start at `x0`, and maximize the
stage payoff built from the prescribed subgradients and prox function. The full displayed
objective adds a history-dependent constant to that payoff. -/
#check (@_root_.DualAveraging.Trajectory :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    Set E → (ℕ → E) → (E → ℝ) → NNRealˣ → NNRealˣ → E → Type u)

#check (@_root_.DualAveraging.objective_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (subgradient : ℕ → E) (prox : E → ℝ) (M v : NNRealˣ) (x0 : E)
    (trajectory : ℕ → E) (k : ℕ) (y : E),
      _root_.DualAveraging.objective subgradient prox M v x0 trajectory k y =
        (1 / ((k + 1 : ℕ) : ℝ)) *
            (∑ i ∈ Finset.range (k + 1), inner ℝ (subgradient i) (y - trajectory i)) -
          _root_.DualAveraging.penaltyWeight M v k * (prox y - prox x0))
