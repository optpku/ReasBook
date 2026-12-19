/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.WithTop
import SunYuanOptimizationTheoryMethods.Chapter11.Definition_11_1_extra_2
import ReasLib.Optimization.LineSearch.FeasibleArmijo

open LineSearch

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Algorithm_11_1_2.lean
Step 1 initializes the upper bound and trial to `(α_max, α) = (+∞, 1)`. In the
algorithm, `d` is a feasible descent direction at `x` and `c1 ∈ Set.Ioo (0 : ℝ) 1`.
Steps 2 and 3 apply the feasible-point Armijo test. An accepted trial stops
with finite upper bound and doubles with infinite upper bound. A rejected
trial becomes the upper bound and the next trial is halved.
-/
#check (_root_.LineSearch.FeasibleArmijo.step_spec :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (c1 : ℝ) (x d : EuclideanSpace ℝ (Fin n)) (state : FeasibleArmijo.State),
    (FeasibleArmijo.step f X c1 x d state =
        FeasibleArmijo.StepResult.continueWith
          { upper := (⊤ : WithTop ℝ)
            trial := 2 * state.trial } ↔
      _root_.feasiblePointArmijoAccepts f X c1 x d state.trial ∧ state.upper = ⊤) ∧
      (FeasibleArmijo.step f X c1 x d state = .stop state.trial ↔
        _root_.feasiblePointArmijoAccepts f X c1 x d state.trial ∧
          ∃ αMax : ℝ, state.upper = αMax) ∧
      (FeasibleArmijo.step f X c1 x d state =
          FeasibleArmijo.StepResult.continueWith
            { upper := (state.trial : WithTop ℝ)
              trial := state.trial / 2 } ↔
        ¬ _root_.feasiblePointArmijoAccepts f X c1 x d state.trial))

#check (_root_.LineSearch.FeasibleArmijo.State : Type)

#check (_root_.LineSearch.FeasibleArmijo.State.initial : FeasibleArmijo.State)

#check (_root_.LineSearch.FeasibleArmijo.State.initial_eq :
    FeasibleArmijo.State.initial =
      { upper := (⊤ : WithTop ℝ)
        trial := 1 })

#check (_root_.LineSearch.FeasibleArmijo.StepResult : Type)

#check (_root_.feasiblePointArmijoAccepts :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → Set E → ℝ → E → E → ℝ → Prop)

#check (_root_.LineSearch.FeasibleArmijo.step :
  ∀ {n : ℕ}, (EuclideanSpace ℝ (Fin n) → ℝ) → Set (EuclideanSpace ℝ (Fin n)) →
    ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      FeasibleArmijo.State → FeasibleArmijo.StepResult)

#check (_root_.LineSearch.FeasibleArmijo.step_eq_stop_iff :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {c1 : ℝ} {x d : EuclideanSpace ℝ (Fin n)} {state : FeasibleArmijo.State},
    FeasibleArmijo.step f X c1 x d state = .stop state.trial ↔
      _root_.feasiblePointArmijoAccepts f X c1 x d state.trial ∧
        ∃ αMax : ℝ, state.upper = αMax)

#check (_root_.LineSearch.FeasibleArmijo.step_eq_expand_iff :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {c1 : ℝ} {x d : EuclideanSpace ℝ (Fin n)} {state : FeasibleArmijo.State},
    FeasibleArmijo.step f X c1 x d state =
      FeasibleArmijo.StepResult.continueWith
        { upper := (⊤ : WithTop ℝ)
          trial := 2 * state.trial } ↔
      _root_.feasiblePointArmijoAccepts f X c1 x d state.trial ∧
        state.upper = ⊤)

#check (_root_.LineSearch.FeasibleArmijo.step_eq_shrink_iff :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {c1 : ℝ} {x d : EuclideanSpace ℝ (Fin n)} {state : FeasibleArmijo.State},
    FeasibleArmijo.step f X c1 x d state =
      FeasibleArmijo.StepResult.continueWith
        { upper := (state.trial : WithTop ℝ)
          trial := state.trial / 2 } ↔
      ¬ _root_.feasiblePointArmijoAccepts f X c1 x d state.trial)
