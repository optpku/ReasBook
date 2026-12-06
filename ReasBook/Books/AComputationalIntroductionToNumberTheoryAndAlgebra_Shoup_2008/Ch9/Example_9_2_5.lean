/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceExecutionModels
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- Exact terminating words after precisely n executions of the body B. -/
def sourceWhilePaths {X : Type*} (A : SourceWordProgram X Bool) (B : SourceWordProgram X X) :
    ℕ → X → Set (List Bool)
  | 0, x => {w | w ∈ A.paths x ∧ A.output x w = false}
  | n + 1, x => {w | ∃ u ∈ A.paths x, A.output x u = true ∧
      ∃ v ∈ B.paths x, ∃ z ∈ sourceWhilePaths A B n (B.output x v), w = u ++ v ++ z}

/-- Probability of reaching the depth-n truncation's forced halt, derived from actual execution words. -/
def sourceWhileSurvival {X : Type*} (A : SourceWordProgram X Bool) (B : SourceWordProgram X X) :
    ℕ → X → ℝ≥0∞
  | 0, _ => 1
  | n + 1, x => ∑' u : A.paths x, if A.output x u.val then
      sourceWordWeight u.val * ∑' v : B.paths x,
        sourceWordWeight v.val * sourceWhileSurvival A B n (B.output x v.val) else 0

/-- Monotone survival limit, almost-sure halting criterion, and the finite-bound/permanent-loop cases. -/
theorem while_loop_halting_analysis {X : Type*} (A : SourceWordProgram X Bool)
    (B : SourceWordProgram X X)
    (hA : ∀ x, sourceHaltingMass (A.paths x) = 1)
    (hB : ∀ x, sourceHaltingMass (B.paths x) = 1) (x : X) :
    let β := sourceWhileSurvival A B
    let limit := sInf (Set.range (fun n => β n x))
    Antitone (fun n => β n x) ∧
    Tendsto (fun n => β n x) atTop (nhds limit) ∧
    (∀ n, (∑ i ∈ Finset.range n, sourceHaltingMass (sourceWhilePaths A B i x)) + β n x = 1) ∧
    sourceHaltingMass (⋃ n, sourceWhilePaths A B n x) = 1 - limit ∧
    (sourceHaltingMass (⋃ n, sourceWhilePaths A B n x) = 1 ↔ limit = 0) ∧
    ((∃ n, β n x = 0) → sourceHaltingMass (⋃ n, sourceWhilePaths A B n x) = 1) ∧
    ((∀ y w, w ∈ A.paths y → A.output y w = true) →
      (∀ n, β n x = 1) ∧ sourceHaltingMass (⋃ n, sourceWhilePaths A B n x) = 0) := by sorry

end AntStatements.Ch9
