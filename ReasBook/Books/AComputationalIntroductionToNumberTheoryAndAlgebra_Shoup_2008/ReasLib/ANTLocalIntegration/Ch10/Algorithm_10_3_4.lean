/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PrimeGeneration
@[expose] public section
noncomputable section
namespace ANT.Ch10
open ANTLocal.PrimeGeneration ANTLocal.RandomPrime ANTLocal.Primality
open scoped ENNReal
/-- RP': sample from exactly [2^(ell-1),2^ell), rejecting failed MR tests. -/
def bitPrimeFuel (ell k : ℕ) (candidate : ℕ → ℕ)
    (witness : ℕ → ℕ → ℕ) (fuel : ℕ) : Option ℕ := by
  classical
  exact ((List.range fuel).find? (fun i => decide (candidate i ∈ bitWindow ell) &&
    mrVerdict (candidate i) k (witness i))).map candidate

/-- Source §10.3.3: exact window, conditional prime uniformity, error and actual
expected time, including the trial-division improvement. -/
theorem fixed_bit_random_prime_generation :
    ∃ plain sieved : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ,
      ∃ A : ℝ, 0 < A ∧ ∀ ell k : ℕ, 2 ≤ ell → 1 ≤ k →
      let spec := fun out : List ℤ => ∃ n : ℕ, n ∈ bitWindow ell ∧ out = [(n:ℤ)]
      ANTLocal.RandomIntRAM.ExpectedWithin plain [(ell:ℤ),(k:ℤ)] spec
        (ENNReal.ofReal (A*((ell:ℝ)^4+(k:ℝ)*(ell:ℝ)^3))) C d ∧
      HasOutputLaw plain [(ell:ℤ),(k:ℤ)] (bitMass ell k) ∧
      ANTLocal.RandomIntRAM.ExpectedWithin sieved [(ell:ℤ),(k:ℤ)] spec
        (ENNReal.ofReal (A*((ell:ℝ)^4/(ANTLocal.IntRAM.bitLength ell:ℝ)+
          (k:ℝ)*(ell:ℝ)^3))) C d ∧
      HasOutputLaw sieved [(ell:ℤ),(k:ℤ)] (sievedBitMass ell k) ∧
      bitError ell k ≤ (4:ℝ)^(-(k:ℤ))*((2^(ell-1):ℕ):ℝ) /
        ((Nat.primeCounting (2^ell) - Nat.primeCounting (2^(ell-1)):ℕ):ℝ) ∧
      bitError ell k ≤ A*(4:ℝ)^(-(k:ℤ))*(ell:ℝ) ∧
      (∀ p q : ℕ, p ∈ bitWindow ell → q ∈ bitWindow ell →
        p.Prime → q.Prime → bitMass ell k p = bitMass ell k q) := by sorry
end ANT.Ch10
end
