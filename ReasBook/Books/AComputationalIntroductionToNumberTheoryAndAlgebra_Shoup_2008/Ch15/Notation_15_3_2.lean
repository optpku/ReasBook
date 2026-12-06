/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFProgramSpecification
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_3_1
@[expose] public section
noncomputable section

namespace Ch15
open AntStatements.Ch15

/-- The fraction of units whose canonical representatives have prime factors at most y. -/
def sefSmoothnessProbability (n y : ℕ) [NeZero n] : ℝ :=
  sourceSEFFraction (sourceSEFSmoothUnits n y)

def sefSmoothUnitCount (n y : ℕ) [NeZero n] : ℕ :=
  (sourceSEFSmoothUnits n y).card

theorem sefSmoothnessProbability_def (n y : ℕ) [NeZero n] :
    sefSmoothnessProbability n y = (sefSmoothUnitCount n y : ℝ) / n.totient := by sorry

theorem sefSmoothnessProbability_eq_card_ratio (n y : ℕ) [NeZero n] (hn : 1 < n)
    (hrough : ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ n) :
    sefSmoothnessProbability n y = (sourceSEFSmoothCount y n : ℝ) / n.totient := by sorry

/-- The ith number of trials includes its independently counted failures and final success. -/
def sefAttemptCounts {n y : ℕ} [NeZero n]
    (trace : SourceSEFTrace n y ((sourceSEFFactorBase y).card + 2)) :
    Fin ((sourceSEFFactorBase y).card + 2) → ℕ :=
  fun i => trace.2.2 i + 1

theorem sefAttemptCounts_apply {n y : ℕ} [NeZero n]
    (trace : SourceSEFTrace n y ((sourceSEFFactorBase y).card + 2))
    (i : Fin ((sourceSEFFactorBase y).card + 2)) :
    sefAttemptCounts trace i = trace.2.2 i + 1 := rfl

/-- The source trace supplies the runtime and output analysis with these same trial counts. -/
alias sef_notation_actual_program := AntStatements.Ch15.sef_total_actual_program

end Ch15
