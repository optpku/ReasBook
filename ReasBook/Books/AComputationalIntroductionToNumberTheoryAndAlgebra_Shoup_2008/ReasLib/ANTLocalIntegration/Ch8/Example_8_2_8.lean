/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8

/-- The three coordinates are the prize, the initial choice, and the opened door. -/
abbrev MontySession := Fin 3 × Fin 3 × Fin 3

/-- The prize and initial choice are independent uniform doors; when two goats
are available the host selects either with equal probability. -/
def montyMass (s : MontySession) : ℝ≥0∞ :=
  if s.2.2 ≠ s.1 ∧ s.2.2 ≠ s.2.1 then
    if s.1 = s.2.1 then 1 / 18 else 1 / 9 else 0

def montyLaw : PMF MontySession := PMF.ofFintype montyMass (by sorry)

/-- Printed Example8.14. Staying wins1/3, switching wins2/3. -/
theorem montyHall_strategy_probabilities :
    montyLaw.toMeasure {s | s.1 = s.2.1} = 1 / 3 ∧
    montyLaw.toMeasure {s | s.1 ≠ s.2.1} = 2 / 3 ∧
    montyLaw.toMeasure {s | s.1 = s.2.1} < montyLaw.toMeasure {s | s.1 ≠ s.2.1} := by sorry

/-- With a fixed first choice, switching selects the unique door that is neither the first
choice nor the revealed door. -/
def montySwitchDoor (choice opened : Fin 3) : Fin 3 :=
  if choice ≠ 0 ∧ opened ≠ 0 then 0 else if choice ≠ 1 ∧ opened ≠ 1 then 1 else 2

/-- The host may use any legal tie-breaking rule. Only the prize marginal is required to
be uniform. The outcome coordinates are the prize door and the door the host reveals. -/
theorem montyHall_arbitrary_host (choice : Fin 3) (p : PMF (Fin 3 × Fin 3))
    (hPrize : p.map Prod.fst = PMF.uniformOfFintype (Fin 3))
    (hHost : ∀ x ∈ p.support, x.2 ≠ choice ∧ x.2 ≠ x.1) :
    p.toMeasure {x | x.1 = choice} = 1 / 3 ∧
      p.toMeasure {x | x.1 = montySwitchDoor choice x.2} = 2 / 3 ∧
      p.toMeasure {x | x.1 = choice} < p.toMeasure {x | x.1 = montySwitchDoor choice x.2} := by sorry

end AntStatements.Ch8
