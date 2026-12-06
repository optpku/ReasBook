/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.ExponentFactoring
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM

@[expose] public section
noncomputable section
open scoped ENNReal BigOperators

namespace Ch10
open ANTLocal.ExponentFactoring ANTLocal.RandomIntRAM ANTLocal.IntRAM

def safePrimeProduct (n : ℕ) : Prop :=
  ∃ p q p' q' ell : ℕ, p.Prime ∧ q.Prime ∧ p'.Prime ∧ q'.Prime ∧ p ≠ q ∧
    n = p * q ∧ p = 2 * p' + 1 ∧ q = 2 * q' + 1 ∧ p.size = ell ∧ q.size = ell

def relationOutput {n : ℕ} (α β : (ZMod n)ˣ) (out : List ℤ) : Prop :=
  ∃ x y : ℤ, out = [x, y] ∧ (x ≠ 0 ∨ y ≠ 0) ∧ α ^ x * β ^ y = 1

def relationInput (n : ℕ) (α β : (ZMod n)ˣ) : List ℤ :=
  [(n : ℤ), ((α : ZMod n).val : ℤ), ((β : ZMod n).val : ℤ)]

def relationFinderSuccess (code : ANTLocal.RandomIntRAM.Program) (n : ℕ) : ℝ≥0∞ := by
  classical
  exact if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    let squares := (Finset.univ : Finset (ZMod n)ˣ).filter IsSquare
    (∑ α ∈ squares, ∑ β ∈ squares,
      outcomeProbability code noOracles (relationInput n α β) (relationOutput α β)) /
      (squares.card : ℝ≥0∞)^2

/-- Printed Exercise 10.13. The input squares are independent uniform
draws. The average includes the coins used by the supplied relation finder. -/
theorem exists_factorizationAlgorithm_of_relationFinder
    (A : ANTLocal.RandomIntRAM.Program)
    (hA : ∃ C d storeC storeD : ℕ, 0 < C ∧
      ∀ n : ℕ, safePrimeProduct n → ∀ α β : (ZMod n)ˣ, IsSquare α → IsSquare β →
        ExpectedWithin A (relationInput n α β)
          (fun out => out = [] ∨ relationOutput α β out)
          (C * (bitLength (n : ℤ) : ℝ≥0∞)^d) storeC storeD) :
    ∃ A' : ANTLocal.RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0 < C ∧
      ∀ n : ℕ, safePrimeProduct n →
        ExpectedWithin A' [(n : ℤ)] (fun out => out = [] ∨ FactorList n out)
          (C * (bitLength (n : ℤ) : ℝ≥0∞)^d) storeC storeD ∧
        ((1/1000 : ℝ≥0∞) ≤ relationFinderSuccess A n →
          (999/1000 : ℝ≥0∞) ≤ outcomeProbability A' noOracles [(n : ℤ)] (FactorList n)) :=
  sorry

end Ch10
