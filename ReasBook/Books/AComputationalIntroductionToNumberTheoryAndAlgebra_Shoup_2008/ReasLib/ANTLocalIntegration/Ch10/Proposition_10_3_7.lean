/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
@[expose] public section
namespace ANT.Ch10
open ANTLocal.RandomPrime
/-- Full three-event conditional-expectation decomposition from source10.11.
The zero-probability conditional means are defined as0 by real division. -/
theorem first_mrs_total_expectation (m k s : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) (hs : 1 < s) :
    mrsFirstMeanRounds m k s =
      conditionalMeanRounds m k s (fun n => ¬ n.Prime ∧ rough n s) *
        candidateProbability m (fun n => ¬ n.Prime ∧ rough n s) +
      conditionalMeanRounds m k s (fun n => ¬ n.Prime ∧ ¬ rough n s) *
        candidateProbability m (fun n => ¬ n.Prime ∧ ¬ rough n s) +
      conditionalMeanRounds m k s Nat.Prime * candidateProbability m Nat.Prime ∧
    conditionalMeanRounds m k s (fun n => ¬ n.Prime ∧ rough n s) ≤ 4/3 ∧
    conditionalMeanRounds m k s (fun n => ¬ n.Prime ∧ ¬ rough n s) = 0 ∧
    conditionalMeanRounds m k s Nat.Prime ≤ k ∧
    mrsFirstMeanRounds m k s ≤
      (4/3:ℝ)*candidateProbability m (fun n => ¬ n.Prime ∧ rough n s) +
        (k:ℝ)*candidateProbability m Nat.Prime ∧
    mrsFirstMeanRounds m k s ≤ (4/3:ℝ)*sigma m s +
      (k:ℝ)*Nat.primeCounting m/((m-1:ℕ):ℝ) := by sorry
end ANT.Ch10
