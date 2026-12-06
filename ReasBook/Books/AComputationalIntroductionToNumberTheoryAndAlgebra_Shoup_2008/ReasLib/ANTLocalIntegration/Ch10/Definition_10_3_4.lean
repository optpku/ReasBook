/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
@[expose] public section
namespace ANT.Ch10
open ANTLocal.RandomPrime
/-- N1 is uniform on2..m. K1 is the genuine early-stopping MR round count after
trial division. The concrete finite averages in RandomPrime represent its law. -/
def firstCandidate (m : ℕ) (sample : Fin (m-1)) : ℕ := sample.val+2
def firstComposite (n : ℕ) : Prop := ¬ n.Prime
def firstPassesTrial (n s : ℕ) : Prop := rough n s
noncomputable abbrev expectedFirstRounds := mrsFirstMeanRounds
/-- Restored end of the JSON-truncated definition: E[K1] bound and its asymptotic.
Prime n≤s exits trial division immediately, so its MR round count is0. -/
theorem first_mrs_round_mean (m k s : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) (hs : 1 < s) :
    expectedFirstRounds m k s ≤ (4/3:ℝ)*sigma m s +
      (k:ℝ)*Nat.primeCounting m/((m-1:ℕ):ℝ) := by sorry

theorem first_mrs_round_asymptotic (s k : ℕ → ℕ) (c : ℕ) (hc : 0 < c)
    (hs : ∀ᶠ m : ℕ in Filter.atTop, 2 ≤ s m ∧ s m ≤ (ANTLocal.IntRAM.bitLength m)^c)
    (hk : ∀ᶠ m : ℕ in Filter.atTop, 1 ≤ k m) :
    Asymptotics.IsBigO Filter.atTop (fun m : ℕ => expectedFirstRounds m (k m) (s m))
      (fun m : ℕ => 1/(ANTLocal.IntRAM.bitLength (s m):ℝ) +
        (k m:ℝ)/(ANTLocal.IntRAM.bitLength m:ℝ)) := by sorry
end ANT.Ch10
