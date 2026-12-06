/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Primality
@[expose] public section
namespace ANT.Ch10
/-- A generator supplies unique exponents in the canonical finite range. -/
theorem prime_unit_unique_discrete_log (p : ℕ) (hp : p.Prime) :
    IsCyclic (ZMod p)ˣ ∧ Nat.card (ZMod p)ˣ = p-1 ∧
      ∃ g : (ZMod p)ˣ, ∀ a : (ZMod p)ˣ,
        ∃! x : Fin (p-1), g ^ x.val = a := by sorry
end ANT.Ch10
