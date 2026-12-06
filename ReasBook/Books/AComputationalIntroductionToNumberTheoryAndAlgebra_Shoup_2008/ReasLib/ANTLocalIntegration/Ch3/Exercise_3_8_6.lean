/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MonoidSLP
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Exercise 3 8 6: source §§3.4 exponentiation refinements.
Costs count actual syntactic square/mul instructions of well-formed executable
straight-line programs; input/output correctness holds for all base values. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch3

/-- Fixed-base precomputation, followed by one circuit per exponent. The
precomputed values are the actual output registers of pre, not an oracle. -/
theorem fixed_base_exponentiation_circuits :
    ∃ K : ℕ, ∀ ell k : ℕ, 0 < ell → 0 < k →
      ∃ pre : MonoidSLP.Circuit, pre.WellFormed 1 ∧
        pre.squarings ≤ ell ∧ pre.multiplications ≤ 2 ^ k ∧
        ∀ e : ℕ, bitLength e ≤ ell →
          ∃ post : MonoidSLP.Circuit, post.WellFormed pre.outputs.length ∧
            post.squarings ≤ ell / k + K ∧ post.multiplications ≤ ell / k + K ∧
            (∀ {G : Type} [CommMonoid G], ∀ alpha : G,
              post.eval (pre.eval [alpha]) = [alpha ^ e]) := by sorry

end ANT.Ch3

end
