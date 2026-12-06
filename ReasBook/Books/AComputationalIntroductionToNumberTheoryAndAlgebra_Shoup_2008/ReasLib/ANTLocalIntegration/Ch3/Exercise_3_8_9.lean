/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MonoidSLP
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Exercise 3 8 9: source §§3.4 exponentiation refinements.
Costs count actual syntactic square/mul instructions of well-formed executable
straight-line programs; input/output correctness holds for all base values. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch3

/-- The leading fragment in the JSON belongs to the preceding exercise.
Exercise3.40 is a fixed positive number k of simultaneous bases and exponents. -/
theorem simultaneous_fixed_number_of_powers (k : ℕ) (hk : 0 < k) :
    ∃ T : ℕ → ℝ, T =O[Filter.atTop] (fun ell : ℕ ↦ (ell : ℝ) / (bitLength ell : ℝ)) ∧
      ∀ ell : ℕ, 0 < ell → ∀ e : Fin k → ℕ, (∀ i, bitLength (e i) ≤ ell) →
        ∃ circuit : MonoidSLP.Circuit, circuit.WellFormed k ∧
          circuit.squarings ≤ ell ∧ (circuit.multiplications : ℝ) ≤ T ell ∧
          (∀ {G : Type} [CommMonoid G], ∀ alpha : Fin k → G,
            circuit.eval (List.ofFn alpha) = [∏ i, alpha i ^ e i]) := by sorry

end ANT.Ch3

end
