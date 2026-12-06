/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality ANTLocal.RandomPrime
open scoped ENNReal
/-- K1 is the concrete number of executed rounds; its finite mean is explicit. -/
theorem first_iteration_mean_round_bound (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    firstCompositeMean m k ≤ 4/3 ∧
    firstMeanRounds m k ≤ 4/3 + (k:ℝ)*Nat.primeCounting m / ((m-1:ℕ):ℝ) := by sorry

/-- Equations10.6 and preceding first-iteration estimate, for actual RAM runs.
Constants are uniform in both m and k; output laws fix the modeled procedures. -/
theorem random_prime_actual_expected_time :
    ∃ first total : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ,
      ∃ A : ℝ, 0 < A ∧ ∀ m k : ℕ, 2 ≤ m → 1 ≤ k →
      let ell : ℝ := ANTLocal.IntRAM.bitLength m
      ANTLocal.RandomIntRAM.ExpectedWithin first [(m:ℤ),(k:ℤ)]
        (fun out => ∃ n : ℕ, 2 ≤ n ∧ n ≤ m ∧
          (out = [(n:ℤ),0] ∨ out = [(n:ℤ),1]))
        (ENNReal.ofReal (A*(ell^3+(k:ℝ)*ell^2))) C d ∧
      (∀ n : ℕ, ∀ b : Fin 2,
        ANTLocal.RandomIntRAM.outcomeProbability first ANTLocal.RandomIntRAM.noOracles
          [(m:ℤ),(k:ℤ)] (fun out => out = [(n:ℤ),(b.val:ℤ)]) =
          ENNReal.ofReal (if 2 ≤ n ∧ n ≤ m then
            (if b.val = 1 then acceptance n k else 1-acceptance n k) /
              ((m-1:ℕ):ℝ) else 0)) ∧
      ANTLocal.RandomIntRAM.ExpectedWithin total [(m:ℤ),(k:ℤ)] (rangeOutput m)
        (ENNReal.ofReal (A*(ell^4+(k:ℝ)*ell^3))) C d ∧
      HasOutputLaw total [(m:ℤ),(k:ℤ)] (rpMass m k) := by sorry
end ANT.Ch10
