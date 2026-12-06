/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.Asymptotics.Defs

/-! Shoup, §4.6.1. Alice emits the leading digits using the digit recurrence.
Bob obtains the rational in lowest terms by the extended Euclidean algorithm.
The fixed programs are charged by the actual instruction count. -/

@[expose] public section

namespace RationalReconstruction

open Filter ANTLocal.IntRAM

def HasLinearBudget (k : ℕ → ℝ) : Prop :=
  Asymptotics.IsBigO atTop k (fun M : ℕ ↦ (M.size : ℝ))

def digitBudget (M : ℕ) : ℕ := 2 * M.size

theorem proposition_4_7_2_digit_budget :
    HasLinearBudget (fun M ↦ (digitBudget M : ℝ)) ∧
      ∀ M : ℕ, 0 < M → 1 ≤ digitBudget M ∧ 2 * M ^ 2 < 10 ^ digitBudget M :=
  sorry

def aliceDigitMessage (M s t : ℕ) : List ℤ :=
  (DigitExpansion.aliceDigitArray s t (digitBudget M)).map Int.ofNat

/-- The emitted digit string determines the original bounded rational. -/
theorem alice_digit_success (M s t s' t' : ℕ)
    (hst : s < t) (htM : t ≤ M) (hst' : s' < t') (htM' : t' ≤ M)
    (h : aliceDigitMessage M s t = aliceDigitMessage M s' t') :
    (s : ℚ) / t = (s' : ℚ) / t' :=
  sorry

/-- The source's two uniform algorithmic bounds, with actual RAM executions
and a normalized numerator-denominator pair as Bob's result. -/
theorem proposition_4_7_2_run_time_of_digit_budget :
    ∃ alice bob : Program, ∃ C d : ℕ, 0 < C ∧
      ∀ M s t : ℕ, s < t → t ≤ M →
        let z : ℚ := (s : ℚ) / t
        let message := aliceDigitMessage M s t
        let budget : ℝ := (C : ℝ) * (M.size : ℝ)^2
        ComputesWithin alice [(M : ℤ), (s : ℤ), (t : ℤ)] message budget C d ∧
        ComputesWithin bob ((M : ℤ) :: message) [z.num, (z.den : ℤ)] budget C d :=
  sorry

/-- Bob reconstructs the exact rational from the integer formed from Alice's digits. -/
theorem bob_digit_success (M s t : ℕ) (hst : s < t) (htM : t ≤ M) :
    bobReconstruct M (digitBudget M) (highDigits s t (digitBudget M)) =
      some ((s : ℚ) / t) := by
  have hM : 0 < M := (Nat.zero_lt_of_lt hst).trans_le htM
  obtain ⟨hk, hbig⟩ := proposition_4_7_2_digit_budget.2 M hM
  exact exercise_4_7_1_recoverable M (digitBudget M) s t hk hst htM hbig

end RationalReconstruction
