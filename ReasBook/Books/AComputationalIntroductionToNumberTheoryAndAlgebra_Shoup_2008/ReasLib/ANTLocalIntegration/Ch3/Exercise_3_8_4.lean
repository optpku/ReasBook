/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MonoidSLP
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Exercise 3 8 4: source §§3.4 exponentiation refinements.
Costs count actual syntactic square/mul instructions of well-formed executable
straight-line programs; input/output correctness holds for all base values. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch3

/-- Full-table 2^t-ary exponentiation: one actual circuit works for every
value of alpha. The constant accounts for endpoints/precomputation conventions. -/
theorem radix_exponentiation_circuit :
    ∃ K : ℕ, ∀ ell t e : ℕ, 0 < ell → 0 < t → 0 < e → bitLength e = ell →
      ∃ circuit : MonoidSLP.Circuit, circuit.WellFormed 1 ∧
        circuit.squarings ≤ ell ∧ circuit.multiplications ≤ 2 ^ t + ell / t + K ∧
        (∀ {G : Type} [CommMonoid G], ∀ alpha : G, circuit.eval [alpha] = [alpha ^ e]) := by sorry

/-- Choosing the window size makes the additional multiplication count
O(ell/len ell), while the squaring count remains at most ell. -/
theorem optimal_radix_exponentiation_circuit :
    ∃ T : ℕ → ℝ, T =O[Filter.atTop] (fun ell : ℕ ↦ (ell : ℝ) / (bitLength ell : ℝ)) ∧
      ∀ ell e : ℕ, 0 < ell → 0 < e → bitLength e = ell →
        ∃ circuit : MonoidSLP.Circuit, circuit.WellFormed 1 ∧
          circuit.squarings ≤ ell ∧ (circuit.multiplications : ℝ) ≤ T ell ∧
          (∀ {G : Type} [CommMonoid G], ∀ alpha : G, circuit.eval [alpha] = [alpha ^ e]) := by sorry

/-- Odd-power tables (sliding windows) reduce the table term to 2^(t-1). -/
theorem odd_table_exponentiation_circuit :
    ∃ K : ℕ, ∀ ell t e : ℕ, 0 < ell → 0 < t → 0 < e → bitLength e = ell →
      ∃ circuit : MonoidSLP.Circuit, circuit.WellFormed 1 ∧
        circuit.squarings ≤ ell ∧ circuit.multiplications ≤ 2 ^ (t - 1) + ell / t + K ∧
        (∀ {G : Type} [CommMonoid G], ∀ alpha : G, circuit.eval [alpha] = [alpha ^ e]) := by sorry

end ANT.Ch3

end
