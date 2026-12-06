/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_7_1_MertensConstants
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.Basic

/-!
# Strong form of Mertens' theorem for reciprocal primes

Reusable statement layer for Exercise 5.3.8 (Shoup, Exercise 5.11): the remainder
`∑_{p ≤ x} 1/p - log log x` converges, so it is `o(1)`. The constant is the concrete
Meissel–Mertens constant `Nat.mertensConstantA` of Theorem 5.7.1.
-/

@[expose] public section

open Filter Asymptotics Topology

namespace Nat

/-- The remainder in the stronger form of Mertens' theorem converges:
`∑_{p ≤ x} 1/p - log log x` tends to `Nat.mertensConstantA`. -/
theorem sumPrimeReciprocals_tendsto_logLog_add_mertensConstantA :
    Tendsto (fun x : ℝ ↦ sumPrimeReciprocals x - Real.log (Real.log x)) atTop
      (𝓝 mertensConstantA) :=
  sorry

/-- The stronger form of Mertens' theorem in `o(1)` form:
`∑_{p ≤ x} 1/p - (log log x + Nat.mertensConstantA) = o(1)` as `x → ∞`. -/
theorem sumPrimeReciprocals_isLittleO_logLog_add_mertensConstantA :
    (fun x : ℝ ↦ sumPrimeReciprocals x - (Real.log (Real.log x) + mertensConstantA))
      =o[atTop] fun _ : ℝ ↦ (1 : ℝ) :=
  sorry

end Nat
