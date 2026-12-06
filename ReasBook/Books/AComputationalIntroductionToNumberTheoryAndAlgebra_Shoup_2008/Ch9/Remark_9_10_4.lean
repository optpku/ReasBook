/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Proposition_9_10_6

/-! The last runtime statement of §9.6 for RFN with a deterministic
primality tester. The bound is uniform in the input size. -/

@[expose] public section
open scoped ENNReal
namespace AntStatements.Ch9

/-- RFN on input (m) uses expected time at most
(K\operatorname{len}(m)^2	au(\operatorname{len}(m))) and outputs the
factored integer with the exact RFN distribution. The tester and RFN are
programs and the runtime is measured in their executions. -/
theorem remark_9_10_4_expected_runtime (tester : ANTLocal.IntRAM.Program) (τ : ℕ → ℝ)
    (htester : SourceDeterministicPrimalityTime tester τ) :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (m : ℕ) [NeZero m] (hm : 2 ≤ m),
        ANTLocal.RandomIntRAM.ExpectedWithin program [(m : ℤ)] (sourceFactoredResult m)
          (ENNReal.ofReal (K * (m.size : ℝ)^2 * τ m.size)) C d ∧
        ∀ fs : List ℕ, ANTLocal.RandomIntRAM.outcomeProbability program
          ANTLocal.RandomIntRAM.noOracles [(m : ℤ)]
          (fun out => out = fs.map Int.ofNat) = sourceRFNFinalLaw m fs :=
  rfn_actual_expected_runtime tester τ htester

end AntStatements.Ch9
