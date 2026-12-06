/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Primality
@[expose] public section
namespace ANT.Ch10
/-- The source's prime factors are odd and their exponents are positive. -/
theorem odd_prime_power_unit_structure (p e : ℕ) (hp : p.Prime)
    (hodd : Odd p) (he : 0 < e) :
    IsCyclic (ZMod (p^e))ˣ ∧
    Nat.card (ZMod (p^e))ˣ = Nat.totient (p^e) ∧
    Nat.totient (p^e) = p^(e-1)*(p-1) := by sorry
end ANT.Ch10
