/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_14

/-! Printed Exercise 11.13, also extracted as Exercise 11.6.14.
The input includes the list of primes dividing (p-1) up to the positive
integer cutoff. Their full prime powers define (Q_p(y)). -/

@[expose] public section
namespace DiscreteLog

open AntStatements.Ch11

/-- One RAM program computes the unique exponent below (p-1) from the
supplied data, with a uniform constant and polynomial exponent in the
source time bound. -/
theorem exercise_11_6_12_discreteLog_cost :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime] (y xHat : ℕ), 0 < y →
      ∀ (qs : List ℕ), qs.Nodup → qs.toFinset = sourceSmallPrimes p y →
      ∀ (γ α : (ZMod p)ˣ), orderOf γ = p - 1 →
      ∀ x : ℕ, x < p - 1 → γ ^ x = α → x < xHat →
        ANTLocal.IntRAM.ComputesWithin program
          ([(p : ℤ), (y : ℤ), (xHat : ℤ), ((γ : ZMod p).val : ℤ), ((α : ZMod p).val : ℤ)] ++
            qs.map Int.ofNat)
          [(x : ℤ)]
          (K * (Real.sqrt y + Real.sqrt ((xHat : ℝ) / sourceSmallPrimePowerPart p y)) *
            (p.size + 1)^e) C d :=
  short_exponent_actual_program

end DiscreteLog
