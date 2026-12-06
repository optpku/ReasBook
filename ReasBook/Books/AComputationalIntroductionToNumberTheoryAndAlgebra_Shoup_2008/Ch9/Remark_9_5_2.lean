/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Notation_9_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Proposition_9_5_4
@[expose] public section
noncomputable section
namespace AntStatements.Ch9
/-- The named first-iteration variables are projections of the actual prime-trial law. -/
def rpFirstN : ℕ × Bool → ℕ := Prod.fst
def rpFirstHalts : Set (ℕ × Bool) := {o | o.2 = true}
def rpFirstComposite : Set (ℕ × Bool) := {o | ¬ o.1.Prime}
/-- The fixed input bit length is the actual binary length. -/
def rpInputBitLength (m : ℕ) : ℕ := m.size
/-- Running time is attached to actual accumulated machine execution, not an unconstrained field. -/
alias rp_named_run_actual_time := rp_actual_expected_runtime

noncomputable def rpRunL {Ω : Type*} (draw : ℕ → Ω → GenerateTest.Trial ℕ)
    (ω : Ω) : Option ℕ :=
  GenerateTest.iterationCount draw ω

noncomputable def rpRunZ {Ω : Type*} (draw : ℕ → Ω → GenerateTest.Trial ℕ)
    (ω : Ω) : ENNReal :=
  GenerateTest.totalTime draw ω

noncomputable def rpRunN {Ω : Type*} (draw : ℕ → Ω → GenerateTest.Trial ℕ)
    (ω : Ω) : Option ℕ :=
  GenerateTest.output draw ω
alias rpRunZ₁ := rpRunFirstTime
alias rpRunN₁ := rpRunFirstCandidate
alias rpRunH₁ := rpRunFirstHaltingEvent
alias rpRunC₁ := rpRunFirstCompositeEvent

end AntStatements.Ch9
