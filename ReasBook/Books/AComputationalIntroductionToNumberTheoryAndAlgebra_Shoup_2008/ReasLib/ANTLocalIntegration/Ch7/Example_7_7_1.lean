/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Basic

/-! # Example 7 7 1: local Statement stage, source chapter7. -/

@[expose] public section

namespace ANT.Ch7

/-- Prime-power CRT decomposition, including the induced isomorphism on units.
Distinct primes and positive exponents are precisely the factorization data. -/
theorem prime_power_crt {k : ℕ} (p e : Fin k → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (he : ∀ i, 0 < e i) (hpair : Function.Injective p) :
    (∃ θ : ZMod (∏ i, p i ^ e i) ≃+* (∀ i, ZMod (p i ^ e i)),
      ∀ a : ℤ, ∀ i, θ (a : ZMod (∏ i, p i ^ e i)) i = (a : ZMod (p i ^ e i))) ∧
    Nonempty ((ZMod (∏ i, p i ^ e i))ˣ ≃* (∀ i, (ZMod (p i ^ e i))ˣ)) ∧
    (∀ i, Nat.card (ZMod (p i ^ e i))ˣ = p i ^ (e i - 1) * (p i - 1)) := by sorry

end ANT.Ch7

end
