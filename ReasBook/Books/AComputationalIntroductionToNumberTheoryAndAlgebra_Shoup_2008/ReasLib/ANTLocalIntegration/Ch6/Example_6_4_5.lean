/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Example 6 4 5: source-faithful local Statement stage. -/

@[expose] public section

namespace ANT.Ch6

/-- The squaring homomorphism on the abelian unit group. -/
def unitSquareHom (n : ℕ) : (ZMod n)ˣ →* (ZMod n)ˣ where
  toFun := fun a ↦ a ^ 2
  map_one' := one_pow 2
  map_mul' := fun a b ↦ mul_pow a b 2

/-- The square image has (p-1)/2 elements and the kernel consists of ±1. -/
theorem odd_prime_square_image_kernel (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2) :
    Nat.card (unitSquareHom p).range = (p - 1) / 2 ∧
      ((unitSquareHom p).ker : Set (ZMod p)ˣ) = {1, -1} := by sorry

end ANT.Ch6

end
