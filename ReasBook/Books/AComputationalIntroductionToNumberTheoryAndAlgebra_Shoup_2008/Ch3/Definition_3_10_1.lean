/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_9_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_9_2

/-! # Historical multiplication bounds in source §3.6.
The paragraph attributes Karatsuba's bound and Schönhage's linear integer-RAM
bound; these are historical assertions in the supplied edition, not statements
about today's fastest algorithms. Both mathematical runtime claims use actual
binary-input RAM executions, rather than an assigned multiplication-cost field.
-/

@[expose] public section

open Asymptotics ANTLocal.IntRAM

namespace ANT.Ch3

theorem source_karatsuba_bound :
    ∃ program : Program, ∃ T : ℕ → ℝ, ∃ C d : ℕ, 0 < C ∧
      T =O[Filter.atTop] (fun ell : ℕ ↦ (ell : ℝ) ^ (Real.log 3 / Real.log 2)) ∧
      ∀ ell a b : ℕ, 0 < ell → 0 < a → 0 < b →
        bitLength (a : ℤ) ≤ ell → bitLength (b : ℤ) ≤ ell →
        ComputesWithin program [(a : ℤ), (b : ℤ)] [(a * b : ℕ)] (T ell) C d :=
  karatsuba_multiplication

theorem source_linear_ram_bound :
    ∃ program : Program, ∃ T : ℕ → ℝ, ∃ C d : ℕ, 0 < C ∧
      T =O[Filter.atTop] (fun ell : ℕ ↦ (ell : ℝ)) ∧
      ∀ ell a b : ℕ, 0 < ell → 0 < a → 0 < b →
        bitLength (a : ℤ) ≤ ell → bitLength (b : ℤ) ≤ ell →
        ComputesWithin program [(a : ℤ), (b : ℤ)] [(a * b : ℕ)] (T ell) C d :=
  linear_ram_multiplication

end ANT.Ch3

end
