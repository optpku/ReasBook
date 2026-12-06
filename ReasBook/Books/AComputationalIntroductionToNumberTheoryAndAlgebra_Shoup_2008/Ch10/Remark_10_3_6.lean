/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime

/-! Source §10.3.1, printed page 314. The odd-composite bound follows from
the one-round strong-liar bound. The prime 2 exits before random trials. -/

@[expose] public section
namespace Ch10

open ANTLocal.Primality ANTLocal.RandomPrime

theorem remark_10_3_6_odd_composite_rounds_one {n k : ℕ}
    (hn : 2 < n) (hodd : Odd n) (hcomp : ¬ n.Prime) (hk : 0 < k)
    (witness : ℕ → ℕ) (hbad : roundAccept n (witness 0) = false) :
    mrRounds n k witness = 1 ∧ mrVerdict n k witness = false :=
  sorry

theorem remark_10_3_6_first_round_rejection_probability {n : ℕ}
    (hn : 2 < n) (hodd : Odd n) (hcomp : ¬ n.Prime) :
    3/4 ≤ 1 - oneRoundProbability n :=
  sorry

theorem remark_10_3_6_prime_rounds_all {n k : ℕ} (hprime : n.Prime)
    (hn : 2 < n) (witness : ℕ → ℕ)
    (hw : ∀ i < k, 1 ≤ witness i ∧ witness i < n) :
    mrRounds n k witness = k ∧ mrVerdict n k witness = true :=
  sorry

theorem remark_10_3_6_two (k : ℕ) (witness : ℕ → ℕ) :
    mrRounds 2 k witness = 0 ∧ mrVerdict 2 k witness = true := by
  simp [mrRounds, mrVerdict]

end Ch10
