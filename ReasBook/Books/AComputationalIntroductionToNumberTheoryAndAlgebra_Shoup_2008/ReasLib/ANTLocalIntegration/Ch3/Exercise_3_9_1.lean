/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Ring

/-! # Exercise 3 9 1: source §3.5.
Programs, actual executions, binary I/O and all intermediate-size bounds are
explicit in the shared deterministic RAM model. Proof stage may remain sorry. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM

namespace ANT.Ch3

/-- Karatsuba's three-product recombination identity, over signed integers so
the two differences may be negative. -/
theorem karatsuba_identity (a₀ a₁ b₀ b₁ : ℤ) (k : ℕ) :
    (a₁ * 2 ^ k + a₀) * (b₁ * 2 ^ k + b₀) =
      a₁ * b₁ * 2 ^ (2 * k) +
      (a₀ * b₀ + a₁ * b₁ - (a₀ - a₁) * (b₀ - b₁)) * 2 ^ k + a₀ * b₀ := by ring

/-- Given the three products, a real binary RAM recombines them in O(ell) time.
The input does not supply the desired product as a correctness certificate. -/
theorem karatsuba_recombination_linear :
    ∃ program : Program, ∃ T : ℕ → ℝ, ∃ C d : ℕ, 0 < C ∧
      T =O[Filter.atTop] (fun ell : ℕ ↦ (ell : ℝ)) ∧
      ∀ ell a₀ a₁ b₀ b₁ k : ℕ,
        0 < ell → 0 < a₁ * 2 ^ k + a₀ → 0 < b₁ * 2 ^ k + b₀ →
        a₀ < 2 ^ k → b₀ < 2 ^ k →
        bitLength (a₁ * 2 ^ k + a₀ : ℤ) ≤ ell →
        bitLength (b₁ * 2 ^ k + b₀ : ℤ) ≤ ell →
        ComputesWithin program [(k : ℤ), (a₀ : ℤ) * b₀, (a₁ : ℤ) * b₁,
          ((a₀ : ℤ) - a₁) * ((b₀ : ℤ) - b₁)]
          [((a₁ : ℤ) * 2 ^ k + a₀) * ((b₁ : ℤ) * 2 ^ k + b₀)] (T ell) C d := by sorry

theorem karatsuba_multiplication :
    ∃ program : Program, ∃ T : ℕ → ℝ, ∃ C d : ℕ, 0 < C ∧
      T =O[Filter.atTop] (fun ell : ℕ ↦ (ell : ℝ) ^ (Real.log 3 / Real.log 2)) ∧
      ∀ ell a b : ℕ, 0 < ell → 0 < a → 0 < b →
        bitLength (a : ℤ) ≤ ell → bitLength (b : ℤ) ≤ ell →
        ComputesWithin program [(a : ℤ), (b : ℤ)] [(a * b : ℕ)] (T ell) C d := by sorry

end ANT.Ch3

end
