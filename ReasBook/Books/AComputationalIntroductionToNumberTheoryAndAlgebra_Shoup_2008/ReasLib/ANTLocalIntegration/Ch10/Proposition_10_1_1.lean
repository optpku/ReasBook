/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Primality
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality
/-- Case 2 includes all intermediate kernel and geometric-sum identities. -/
theorem odd_prime_power_liars (p e : ℕ) (hp : p.Prime) (hodd : Odd p)
    (he : 1 < e) :
    sourceLiars (p^e) ⊆ (powerMap (p^e) (p^e-1) 0).ker ∧
    Nat.card (powerMap (p^e) (p^e-1) 0).ker =
      Nat.gcd (p^(e-1)*(p-1)) (p^e-1) ∧
    Nat.gcd (p^(e-1)*(p-1)) (p^e-1) = p-1 ∧
    (p-1 : ℝ) = ((p^e-1 : ℕ) : ℝ) /
      (∑ j ∈ Finset.range e, (p:ℝ)^j) ∧
    4 * liarCard (p^e) ≤ p^e-1 := by sorry
end ANT.Ch10
