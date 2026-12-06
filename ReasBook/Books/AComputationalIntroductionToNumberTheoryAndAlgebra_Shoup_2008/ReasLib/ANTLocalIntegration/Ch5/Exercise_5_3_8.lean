/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_8_MertensConstant

/-!
# Exercise 5.3.8: the strong form of Mertens' theorem

Shoup, Exercise 5.11: for the sum `∑_{p ≤ x} 1/p` over primes one has
`∑_{p ≤ x} 1/p = log log x + A + o(1)`. Here `A` is the concrete Meissel–Mertens constant
`Nat.mertensConstantA`; the printed value `A ≈ 0.261497212847643` is contextual and is not
part of the theorem. No estimate of `A` is needed, only its convergence.
-/

@[expose] public section

open Filter Asymptotics

namespace Nat

/-- Exercise 5.3.8: `∑_{p ≤ x} 1/p = log log x + Nat.mertensConstantA + o(1)`, where
`Nat.mertensConstantA` is the Meissel–Mertens constant `A ≈ 0.261497212847643`. -/
theorem sumPrimeReciprocals_logLog_add_mertensConstantA_littleO :
    (fun x : ℝ ↦ sumPrimeReciprocals x - (Real.log (Real.log x) + mertensConstantA))
      =o[atTop] fun _ : ℝ ↦ (1 : ℝ) :=
  sorry

end Nat
