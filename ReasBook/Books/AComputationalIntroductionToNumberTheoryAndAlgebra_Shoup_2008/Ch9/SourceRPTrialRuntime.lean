/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourcePrimalityRuntime

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- One actual RP iteration uniformly samples a candidate in 2..m, executes the
given real one-sided test, and returns the sampled candidate and Boolean verdict. -/
theorem rp_actual_first_iteration
    (tester : ANTLocal.RandomIntRAM.Program) (test : SourcePrimalityTest)
    (τ : ℕ → ℝ) (hτ : SourceProbabilisticPrimalityTime tester test τ) :
    ∃ iteration : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ m : ℕ, 2 ≤ m →
      ANTLocal.RandomIntRAM.ExpectedWithin iteration [(m : ℤ)]
        (fun out => ∃ n : ℕ, 2 ≤ n ∧ n ≤ m ∧
          (out = [(n : ℤ),0] ∨ out = [(n : ℤ),1]))
        (K * ENNReal.ofReal (τ m.size)) C d ∧
      (∀ n : ℕ, ∀ b : Bool,
        ANTLocal.RandomIntRAM.outcomeProbability iteration ANTLocal.RandomIntRAM.noOracles
          [(m : ℤ)] (fun out => out = [(n : ℤ),if b then 1 else 0]) =
            sourcePrimeTrial (Finset.Icc 2 m) (by sorry) test (n,b)) := by sorry

theorem rp_first_iteration_law (m : ℕ) (hm : 2 ≤ m) (test : SourcePrimalityTest)
    (ε : ℝ) (hε : 0 ≤ ε) (htest : sourceFalsePositiveBound test ε) :
    let p := sourcePrimeTrial (Finset.Icc 2 m) (by sorry) test
    p.map Prod.fst = PMF.uniformOfFinset (Finset.Icc 2 m) (by sorry) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ m →
      p.toMeasure.real {(a,b) | a = n ∧ b = true} /
        p.toMeasure.real {(a,_) | a = n} = (test.acceptProbability n : ℝ)) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ m → n.Prime →
      p.toMeasure.real {(a,b) | a = n ∧ b = true} /
        p.toMeasure.real {(a,_) | a = n} = 1) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ m → ¬ n.Prime →
      p.toMeasure.real {(a,b) | a = n ∧ b = true} /
        p.toMeasure.real {(a,_) | a = n} ≤ ε) := by sorry

end AntStatements.Ch9
