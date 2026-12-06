/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

/-- A legal strategy sees only the sum and chooses a face and whether to double the one-dollar bet. -/
structure DiceDoublingStrategy where
  guess : ℕ → Fin 6
  double : ℕ → Bool

def diceDoublingPayoff (s : DiceDoublingStrategy) (o : Fin 6 × Fin 6) : ℝ :=
  let total := o.1.val + o.2.val + 2
  let stake : ℝ := if s.double total then 2 else 1
  if s.guess total = o.1 ∨ s.guess total = o.2 then stake else -stake

def diceDoublingExpectation (s : DiceDoublingStrategy) : ℝ :=
  (∑ o : Fin 6 × Fin 6, diceDoublingPayoff s o) / 36

/-- Guess1 at sums≤7 and6 otherwise. Double at sums2,3,4,10,11,12. -/
def optimalDiceDoublingStrategy : DiceDoublingStrategy where
  guess total := if total ≤ 7 then 0 else 5
  double total := decide (total ≤ 4 ∨ 10 ≤ total)

/-- This legal sum-based strategy has expected net winnings one third of a dollar and is optimal. -/
theorem dice_doubling_optimal :
    diceDoublingExpectation optimalDiceDoublingStrategy = 1 / 3 ∧
    ∀ s : DiceDoublingStrategy,
      diceDoublingExpectation s ≤ diceDoublingExpectation optimalDiceDoublingStrategy := by sorry
end AntStatements.Ch8
