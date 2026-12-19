/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Exercise_13_1
import Mathlib.Tactic.Recall

noncomputable section
section
variable {n m : ℕ}
local notation "Step" => EuclideanSpace ℝ (Fin n)
local notation "ConstraintPoint" => EuclideanSpace ℝ (Fin m)
local notation "Decision" => EuclideanSpace ℝ (Fin (n + 1))
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "Jacobian" => Matrix (Fin n) (Fin m) ℝ

-- S-102-L179
recall _root_.reformulatedQuadraticProgram_objective_eq (g : Step) (B : MatrixN) (σ : ℝ)
    (c : ConstraintPoint) (A : Jacobian) (Δ : ℝ) (x : Decision) :
    (reformulatedQuadraticProgram g B σ c A Δ).objective x =
      quadraticModelObjective g B (stepComponent x) + σ * slackComponent x

-- S-102-L191
recall _root_.mem_reformulatedQuadraticProgram_feasibleSet_iff [Nonempty (Fin n)]
    (g : Step) (B : MatrixN) (σ : ℝ)
    (c : ConstraintPoint) (A : Jacobian) (Δ : ℝ) (x : Decision) :
    x ∈ (reformulatedQuadraticProgram g B σ c A Δ).feasibleSet ↔
      stepComponent x ∈ trustRegionPenaltyFeasibleSet linftyNorm Δ ∧
        0 ≤ slackComponent x ∧
          ∀ i : Fin m, -(linearizedConstraintValue c A (stepComponent x) i) ≤ slackComponent x

-- S-102-L248
recall _root_.exactEpigraphLift_mem_reformulatedQuadraticProgram_and_subproblem_eq [Nonempty (Fin n)] [Nonempty (Fin m)]
    (g : Step) (B : MatrixN) (σ : ℝ)
    (c : ConstraintPoint) (A : Jacobian) (Δ : ℝ)
    {d : Step} (hd : d ∈ trustRegionPenaltyFeasibleSet linftyNorm Δ) :
    let x := liftDecision d ‖((linearizedConstraintValue c A d)⁻).ofLp‖∞
    x ∈ (reformulatedQuadraticProgram g B σ c A Δ).feasibleSet ∧
      (reformulatedQuadraticProgram g B σ c A Δ).objective x =
        trustRegionPenaltySubproblem linftyNorm Δ (fun y ↦ ‖(y⁻).ofLp‖∞) σ
          (quadraticModelObjective g B) c A ⟨d, hd⟩

-- S-102-L266
recall _root_.projectedStep_mem_trustRegionPenaltyFeasibleSet_and_objective_le_of_reformulatedFeasible [Nonempty (Fin n)] [Nonempty (Fin m)]
    (g : Step) (B : MatrixN) (σ : ℝ)
    (c : ConstraintPoint) (A : Jacobian) (Δ : ℝ)
    (hσ : 0 ≤ σ)
    {x : Decision}
    (hx : x ∈ (reformulatedQuadraticProgram g B σ c A Δ).feasibleSet) :
    stepComponent x ∈ trustRegionPenaltyFeasibleSet linftyNorm Δ ∧
      trustRegionPenaltyObjective
        (fun y ↦ ‖(y⁻).ofLp‖∞)
        σ
        (quadraticModelObjective g B)
        c
        A
        (stepComponent x) ≤
      (reformulatedQuadraticProgram g B σ c A Δ).objective x

end
end
