/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_4_13_TruncatedGeometric
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_7_Uniform
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_4_2_Die
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Geometric

/-!
# Exercise 8.4.13: expected number of rolls until the die shows 1, or until `n` rolls

A fair die is rolled repeatedly until it comes up `1`, or until it has been rolled `n` times,
whichever comes first. The expected number of rolls is the expectation of the stopping count
`min Y n`, where `Y` is the number of rolls through the first `1`.

Use `n` independent fair rolls with `Dice.oneDie`. Face 1 is index 0 in `Fin 6`. The stopping
count includes the first 1, if it occurs, and is otherwise `n`. The expectation is the
finite sum of `(5/6)^k` over `k < n`, or `6 * (1 - (5/6)^n)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

/-- The roll at index `k` shows `1`. -/
def firstOneAt (n : ℕ) (ω : Fin n → Fin 6) (k : ℕ) : Prop :=
  ∃ hk : k < n, ω ⟨k, hk⟩ = 0

/-- The stopping count of the die experiment: the first index `i < n` at which the die shows `1`,
if there is one, and otherwise `n` (all `n` rolls were carried out). -/
noncomputable def truncatedRollCount (n : ℕ) (ω : Fin n → Fin 6) : ℕ :=
  if h : ∃ i : Fin n, ω i = 0 then
    (@Nat.find (firstOneAt n ω) (fun _ ↦ Classical.propDecidable _)
      (Exists.elim h fun i hi ↦ ⟨i.1, i.2, hi⟩) : ℕ) + 1
  else n

/-- If some roll shows `1`, the stopping count is `1` plus the least roll index showing `1`. -/
theorem truncatedRollCount_eq_of_exists {n : ℕ} {ω : Fin n → Fin 6}
    (h : ∃ i : Fin n, ω i = 0) :
    truncatedRollCount n ω =
      (@Nat.find (firstOneAt n ω) (fun _ ↦ Classical.propDecidable _)
        (Exists.elim h fun i hi ↦ ⟨i.1, i.2, hi⟩) : ℕ) + 1 := sorry

/-- If no roll shows `1` in `n` rolls, all `n` rolls are carried out. -/
theorem truncatedRollCount_eq_of_forall {n : ℕ} {ω : Fin n → Fin 6}
    (h : ∀ i : Fin n, ω i ≠ 0) : truncatedRollCount n ω = n := sorry

/-- The stopping count never exceeds the cap `n`. -/
theorem truncatedRollCount_le (n : ℕ) (ω : Fin n → Fin 6) : truncatedRollCount n ω ≤ n := sorry

/-- The joint law of `n` fair rolls: the product `Measure.pi (fun _ : Fin n ↦ Dice.oneDie)` of
the uniform single-die law `Dice.oneDie` on the sample space `Fin n → Fin 6`. -/
noncomputable def fairDieRolls (n : ℕ) : Measure (Fin n → Fin 6) :=
  Measure.pi (fun _ : Fin n ↦ Dice.oneDie)

/-- Exercise 8.4.13. A fair die is rolled repeatedly until it comes up `1`, or until it is rolled
`n` times, whichever comes first. Under the joint law `fairDieRolls n` of `n` fair rolls, the
expected number of rolls `E[truncatedRollCount n]` is the expectation under the truncated
geometric law with success probability 1/6, namely `∑_{k < n} (5/6)^k`. -/
theorem exercise_8_4_13 (n : ℕ) (hn : 1 ≤ n) :
    ∫ ω, (truncatedRollCount n ω : ℝ) ∂(fairDieRolls n) =
      ∑ k ∈ Finset.range n, (5 / 6 : ℝ) ^ k := sorry

/-- The trial count includes the first physical face 1, so it is one plus the number of
failures, truncated at `n`. Each independent die roll succeeds with probability `1/6`. -/
noncomputable def truncatedFirstOneCount (n : ℕ) : Measure ℕ :=
  Measure.map (fun failures : ℕ ↦ min (failures + 1) n)
    (geometricMeasure (⟨1 / 6, by norm_num⟩ : unitInterval))

/-- Tail probability before the cap, from the event that the first `k` rolls miss face 1. -/
theorem fairDieRolls_truncated_tail (n k : ℕ) (hk : k < n) :
    fairDieRolls n {ω | k < truncatedRollCount n ω} = (5 / 6 : ℝ≥0∞) ^ k := by sorry

/-- The expected roll count as the sum of the truncated geometric series. -/
theorem exercise_8_4_13_closed (n : ℕ) :
    ∫ ω, (truncatedRollCount n ω : ℝ) ∂(fairDieRolls n) = 6 * (1 - (5 / 6 : ℝ) ^ n) := by sorry

theorem fairDieRolls_map_truncatedRollCount (n : ℕ) (hn : 1 ≤ n) :
    (fairDieRolls n).map (truncatedRollCount n) = truncatedFirstOneCount n := sorry

end
