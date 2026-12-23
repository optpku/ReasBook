/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.RoundingPotential

/- Proposition 7.8 lies in the scalar concavity / maximizer layer of the centrally symmetric
rounding argument.

Sampled owner-style declarations:
- mathlib `StrictConcaveOn`, the canonical owner for strict concavity on an interval;
- mathlib `IsMaxOn`, the canonical owner for interval maximizers;
- `rankOneUpdatePotential` in `Lemma_7_4`, the matrix-level specialization whose scalar part is the
  same logarithmic objective with `σ = (1 / n) ‖g‖_{G,*}² - 1`;
- `oneSidedRoundingPotential` in `Lemma_7_5`, a nearby chapter scalar maximizer statement with the
  same `IsMaxOn` owner discipline.

Best owner abstraction:
- source-facing: the scalar objective `V(α)` and its distinguished critical point `α*`;
- core/canonical: mathlib's `StrictConcaveOn` and `IsMaxOn`;
- bridge/view: later matrix-level specializations obtained by substituting a concrete `σ`.

Primitive data:
- the dimension parameter `n`;
- the scalar parameter `σ`;
- the interval variable `α`.

Derived API:
- strict concavity on `Set.Ico 0 1`;
- membership of the explicit critical point in that interval;
- the first-order characterization, maximizer characterization, and closed-form value at `α*`.

The scalar coefficient `n (1 + σ) - 1` is not kept as a separate public owner: it is derived data
inside the objective and critical-point formulas. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_8.lean
Under `2 ≤ n` and `0 ≤ σ`, the centrally symmetric rounding objective is maximized
among feasible points exactly at `α* = σ / (n (1 + σ) - 1)`. -/
#check (_root_.centralSymmetryRoundingObjective_isMaxOn_iff :
    ∀ {n : ℕ} {σ : ℝ} (_ : 2 ≤ n) (_ : 0 ≤ σ) {α : ℝ}
    (_ : α ∈ Set.Ico (0 : ℝ) 1),
    IsMaxOn (centralSymmetryRoundingObjective n σ) (Set.Ico (0 : ℝ) 1) α ↔
      α = centralSymmetryRoundingAlphaStar n σ)

#check (_root_.centralSymmetryRoundingObjective : ℕ → ℝ → ℝ → ℝ)

#check (_root_.centralSymmetryRoundingAlphaStar : ℕ → ℝ → ℝ)

#check (_root_.CentralSymmetryRounding.log_arguments_pos :
    ∀ {n : ℕ} {σ α : ℝ} (_ : 1 ≤ n) (_ : -1 ≤ σ) (_ : α ∈ Set.Ico (0 : ℝ) 1),
    0 < 1 - α ∧ 0 < 1 + α * ((n : ℝ) * (1 + σ) - 1))

#check (_root_.CentralSymmetryRounding.hasDerivAt_objective :
    ∀ {n : ℕ} {σ α : ℝ} (_ : α ∈ Set.Ico (0 : ℝ) 1)
    (_ : 0 < 1 + α * (((n : ℝ) * (1 + σ)) - 1)),
    HasDerivAt (centralSymmetryRoundingObjective n σ)
      ((((n : ℝ) * (1 + σ) - 1) / (1 + α * (((n : ℝ) * (1 + σ) - 1))) -
          (((n : ℝ) - 1) / (1 - α)))) α)

#check (_root_.CentralSymmetryRounding.deriv_objective :
    ∀ {n : ℕ} {σ α : ℝ} (_ : 1 ≤ n) (_ : -1 ≤ σ) (_ : α ∈ Set.Ioo (0 : ℝ) 1),
    deriv (centralSymmetryRoundingObjective n σ) α =
      (((n : ℝ) * (1 + σ) - 1) / (1 + α * (((n : ℝ) * (1 + σ) - 1))) -
        (((n : ℝ) - 1) / (1 - α))))

#check (_root_.CentralSymmetryRounding.alphaStar_log_argument :
    ∀ {n : ℕ} {σ : ℝ} (_ : ((n : ℝ) * (1 + σ) - 1) ≠ 0),
    1 + centralSymmetryRoundingAlphaStar n σ * (((n : ℝ) * (1 + σ)) - 1) = 1 + σ)

#check (_root_.CentralSymmetryRounding.alphaStar_mul_coeff :
    ∀ {n : ℕ} {σ : ℝ} (_ : ((n : ℝ) * (1 + σ) - 1) ≠ 0),
    centralSymmetryRoundingAlphaStar n σ * (((n : ℝ) * (1 + σ) - 1)) = σ)

#check (_root_.centralSymmetryRoundingAlphaStar_mem_Ico :
    ∀ {n : ℕ} {σ : ℝ} (_ : 2 ≤ n) (_ : 0 ≤ σ),
    centralSymmetryRoundingAlphaStar n σ ∈ Set.Ico (0 : ℝ) 1)

#check (_root_.CentralSymmetryRounding.strictAntiOn_deriv_objective :
    ∀ {n : ℕ} {σ : ℝ} (_ : 1 ≤ n) (_ : -1 ≤ σ)
    (_ : ((n : ℝ) * (1 + σ) - 1 ≠ 0) ∨ 1 < n),
    StrictAntiOn (deriv (centralSymmetryRoundingObjective n σ)) (Set.Ioo (0 : ℝ) 1))

#check (_root_.CentralSymmetryRounding.deriv_objective_alphaStar :
    ∀ {n : ℕ} {σ : ℝ} (_ : 2 ≤ n) (_ : 0 ≤ σ),
    deriv (centralSymmetryRoundingObjective n σ) (centralSymmetryRoundingAlphaStar n σ) = 0)

#check (_root_.CentralSymmetryRounding.isMaxOn_alphaStar :
    ∀ {n : ℕ} {σ : ℝ} (_ : 2 ≤ n) (_ : 0 ≤ σ),
    IsMaxOn (centralSymmetryRoundingObjective n σ) (Set.Ico (0 : ℝ) 1)
      (centralSymmetryRoundingAlphaStar n σ))

#check (_root_.CentralSymmetryRounding.strictConcaveOn_objective :
    ∀ {n : ℕ} {σ : ℝ} (_ : 1 ≤ n) (_ : -1 ≤ σ)
    (_ : ((n : ℝ) * (1 + σ) - 1 ≠ 0) ∨ 1 < n),
    StrictConcaveOn ℝ (Set.Ico (0 : ℝ) 1) (centralSymmetryRoundingObjective n σ))

#check (_root_.CentralSymmetryRounding.firstOrderCondition_iff : ∀ {n : ℕ} {σ : ℝ} (_ : 1 ≤ n)
    (_ : ((n : ℝ) * (1 + σ) - 1) ≠ 0) {α : ℝ}
    (_ : α ∈ Set.Ico (0 : ℝ) 1)
    (_ : 0 < 1 + α * ((n : ℝ) * (1 + σ) - 1)),
    ((n : ℝ) - 1) / (1 - α) =
        (((n : ℝ) * (1 + σ) - 1) / (1 + α * ((n : ℝ) * (1 + σ) - 1))) ↔
      α = centralSymmetryRoundingAlphaStar n σ)

#check (_root_.centralSymmetryRoundingObjective_alphaStar_value :
    ∀ {n : ℕ} {σ : ℝ} (_ : ((n : ℝ) * (1 + σ) - 1) ≠ 0),
    centralSymmetryRoundingObjective n σ (centralSymmetryRoundingAlphaStar n σ) =
      Real.log (1 + σ) +
        ((n : ℝ) - 1) *
          Real.log
            (((n : ℝ) - 1) * (1 + σ) / ((n : ℝ) * (1 + σ) - 1)))
