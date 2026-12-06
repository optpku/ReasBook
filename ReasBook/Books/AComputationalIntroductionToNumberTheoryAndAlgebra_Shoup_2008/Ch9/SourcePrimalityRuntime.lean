/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomPrime
public import Mathlib.Analysis.Asymptotics.Defs
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- A real deterministic primality implementation and its source worst-case cost bound on all inputs up to ell bits. -/
def SourceDeterministicPrimalityTime (tester : ANTLocal.IntRAM.Program) (τ : ℕ → ℝ) : Prop :=
  (∀ ell, 0 ≤ τ ell) ∧
  Asymptotics.IsBigO atTop (fun ell : ℕ => (ell : ℝ)) τ ∧
  ∃ C d : ℕ, 0 < C ∧ ∀ ell n : ℕ, 2 ≤ n → n.size ≤ ell →
    ANTLocal.IntRAM.ComputesWithin tester [(n : ℤ)] [if n.Prime then 1 else 0] (τ ell) C d

/-- A real one-sided randomized tester, with its exact acceptance law and its genuine expected instruction bound. -/
def SourceProbabilisticPrimalityTime (tester : ANTLocal.RandomIntRAM.Program)
    (test : SourcePrimalityTest) (τ : ℕ → ℝ) : Prop :=
  (∀ ell, 0 ≤ τ ell) ∧
  Asymptotics.IsBigO atTop (fun ell : ℕ => (ell : ℝ)) τ ∧
  ∃ C d : ℕ, 0 < C ∧ ∀ ell n : ℕ, 2 ≤ n → n.size ≤ ell →
    ANTLocal.RandomIntRAM.ExpectedWithin tester [(n : ℤ)]
      (fun out => out = [0] ∨ out = [1]) (ENNReal.ofReal (τ ell)) C d ∧
    ANTLocal.RandomIntRAM.outcomeProbability tester ANTLocal.RandomIntRAM.noOracles [(n : ℤ)]
      (fun out => out = [1]) = ENNReal.ofReal (test.acceptProbability n)

def sourceFactoredResult (m : ℕ) (out : List ℤ) : Prop :=
  ∃ fs : List ℕ, out = fs.map Int.ofNat ∧ (∀ p ∈ fs, p.Prime) ∧ 1 ≤ fs.prod ∧ fs.prod ≤ m

end AntStatements.Ch9
