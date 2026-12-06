/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceNoisyFactored
@[expose] public section
noncomputable section
namespace ANT.Ch10
open ANTLocal.Primality ANTLocal.RandomPrime AntStatements.Ch9
open scoped ENNReal
/-- MR's concrete one-sided tester, supplied to the genuine RS/RFN law. -/
def mrSourceTest (k : ℕ) (hk : 1 ≤ k) : SourcePrimalityTest where
  acceptProbability n := ⟨acceptance n k, by sorry⟩
  accept_prime := by sorry
  reject_one := by sorry

/-- Marginal factor-list law; the source's auxiliary error flag is not an output. -/
def mrRFNMass (m k : ℕ) (hk : 1 ≤ k) (fs : List ℕ) : ℝ :=
  if hm : m = 0 then 0 else
    letI : NeZero m := ⟨hm⟩
    (sourceNoisyRFNFinal m (mrSourceTest k hk)).toMeasure.real {o | o.1 = fs}

/-- SourceExercise10.7: optimized FIRST-ITERATION averaged MR work, as in9.13,
not the false claim that each prime input takes only the average candidate time.
The actual fair-bit machine realizes the MR-instantiated RFN output distribution. -/
theorem rfn_with_miller_rabin_expected_time :
    ∃ P : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k),
      (4:ℝ)^(-(k:ℤ))*(Real.log m+1) ≤ 1/2 →
      let ell : ℝ := ANTLocal.IntRAM.bitLength m
      let lenell : ℝ := ANTLocal.IntRAM.bitLength (ANTLocal.IntRAM.bitLength m)
      ANTLocal.RandomIntRAM.ExpectedWithin P [(m:ℤ),(k:ℤ)]
        (fun out => ∃ fs : List ℕ, out = fs.map Int.ofNat ∧
          (∀ f ∈ fs, 2 ≤ f) ∧ 1 ≤ fs.prod ∧ fs.prod ≤ m)
        (ENNReal.ofReal (A*(ell^5+(k:ℝ)*ell^4*lenell))) C d ∧
      (∀ fs : List ℕ,
        ANTLocal.RandomIntRAM.outcomeProbability P ANTLocal.RandomIntRAM.noOracles
          [(m:ℤ),(k:ℤ)] (fun out => out = fs.map Int.ofNat) =
          ENNReal.ofReal (mrRFNMass m k hk fs)) := by sorry
end ANT.Ch10
end
