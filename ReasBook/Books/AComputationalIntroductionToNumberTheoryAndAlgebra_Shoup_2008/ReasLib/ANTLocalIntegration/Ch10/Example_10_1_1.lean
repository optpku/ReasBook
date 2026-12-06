/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality ANTLocal.RandomPrime
open scoped ENNReal
noncomputable section
/-- The source Euler half-exponent test: all beta_i=±1, with at least one -1. -/
def eulerAccept (n k : ℕ) (a : Fin k → Fin (n-1)) : Prop :=
  (∀ i, (((a i).val+1 : ℕ) : ZMod n)^((n-1)/2) = 1 ∨
    (((a i).val+1 : ℕ) : ZMod n)^((n-1)/2) = -1) ∧
  ∃ i, (((a i).val+1 : ℕ) : ZMod n)^((n-1)/2) = -1

def eulerProbability (n k : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (eulerAccept n k)).card : ℝ) /
    (((n-1)^k : ℕ) : ℝ)

/-- Atlantic City has two-sided error; MR, as a composite recognizer, has one-sided error. -/
theorem primality_recognition_classes (n k : ℕ) (hn : 1 < n)
    (hodd : Odd n) (hk : 1 ≤ k) :
    (n.Prime → 1-eulerProbability n k ≤ (2:ℝ)^(-(k:ℤ))) ∧
    (¬ n.Prime → eulerProbability n k ≤ (2:ℝ)^(-(k:ℤ))) ∧
    (n.Prime → 1-acceptance n k = 0) ∧
    (¬ n.Prime → 1-acceptance n k ≥ 1-(4:ℝ)^(-(k:ℤ))) := by sorry

/-- The classifications have finite actual fair-bit implementations with polynomial time. -/
theorem two_primality_test_implementations :
    ∃ euler mr : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ n k : ℕ, 1 < n → Odd n → 1 ≤ k →
      ANTLocal.RandomIntRAM.ExpectedWithin euler [(n:ℤ),(k:ℤ)]
        (fun out => out = [0] ∨ out = [1])
        (ENNReal.ofReal (A * k * (ANTLocal.IntRAM.bitLength n:ℝ)^3)) C d ∧
      HasOutputLaw euler [(n:ℤ),(k:ℤ)]
        (fun b => if b = 1 then eulerProbability n k else
          if b = 0 then 1-eulerProbability n k else 0) ∧
      ANTLocal.RandomIntRAM.ExpectedWithin mr [(n:ℤ),(k:ℤ)]
        (fun out => out = [0] ∨ out = [1])
        (ENNReal.ofReal (A * k * (ANTLocal.IntRAM.bitLength n:ℝ)^3)) C d ∧
      HasOutputLaw mr [(n:ℤ),(k:ℤ)]
        (fun b => if b = 1 then 1-acceptance n k else
          if b = 0 then acceptance n k else 0) := by sorry
end
end ANT.Ch10
