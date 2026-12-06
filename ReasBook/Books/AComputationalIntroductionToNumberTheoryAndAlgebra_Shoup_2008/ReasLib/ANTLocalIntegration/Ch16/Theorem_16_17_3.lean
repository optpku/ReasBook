/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
@[expose] public section
namespace ANTLocal.Ch16
theorem uniqueFactorization_of_atomic_and_prime_quotients
    (D : Type*) [CommRing D] [IsDomain D]
    (hatomic : ∀ a : D, a ≠ 0 →
      ∃ (u : Dˣ) (l : List D), (∀ p ∈ l, Irreducible p) ∧ a = (u : D) * l.prod)
    (hquot : ∀ p : D, Irreducible p → IsDomain (D ⧸ Ideal.span ({p} : Set D))) :
    UniqueFactorizationMonoid D := by sorry
end ANTLocal.Ch16
