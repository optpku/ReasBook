/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_4

@[expose] public section
namespace Ch10
open Filter

/-- Equation (10.11) for the first uniform candidate, with its actual trial
division and early-stopping Miller–Rabin round count. -/
theorem mrs_expectedRounds_isBigO (s k : ℕ → ℕ) (c : ℕ) (hc : 0 < c)
    (hs : ∀ᶠ m : ℕ in atTop, 2 ≤ s m ∧ s m ≤ (ANTLocal.IntRAM.bitLength m)^c)
    (hk : ∀ᶠ m : ℕ in atTop, 1 ≤ k m) :
    Asymptotics.IsBigO atTop
      (fun m : ℕ => ANTLocal.RandomPrime.mrsFirstMeanRounds m (k m) (s m))
      (fun m : ℕ => 1 / (ANTLocal.IntRAM.bitLength (s m) : ℝ) +
        (k m : ℝ) / (ANTLocal.IntRAM.bitLength m : ℝ)) :=
  ANT.Ch10.first_mrs_round_asymptotic s k c hc hs hk

end Ch10
