/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MonoidSLP
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Exercise 3 8 7: source §§3.4 exponentiation refinements.
Costs count actual syntactic square/mul instructions of well-formed executable
straight-line programs; input/output correctness holds for all base values. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch3

/-- Many powers of one base: r(ell)=O(len ell), total actual monoid
multiplications (including squares and precomputation) O(ell). -/
theorem logarithmically_many_powers (r : ℕ → ℕ)
    (hr : (fun ell : ℕ ↦ (r ell : ℝ)) =O[Filter.atTop]
      (fun ell : ℕ ↦ (bitLength ell : ℝ))) :
    ∃ T : ℕ → ℝ, T =O[Filter.atTop] (fun ell : ℕ ↦ (ell : ℝ)) ∧
      ∀ ell : ℕ, 0 < ell → ∀ e : Fin (r ell) → ℕ, (∀ i, bitLength (e i) ≤ ell) →
        ∃ circuit : MonoidSLP.Circuit, circuit.WellFormed 1 ∧
          ((circuit.squarings + circuit.multiplications : ℕ) : ℝ) ≤ T ell ∧
          (∀ {G : Type} [CommMonoid G], ∀ alpha : G,
            circuit.eval [alpha] = List.ofFn (fun i ↦ alpha ^ e i)) := by sorry

end ANT.Ch3

end
