/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Module.Basic

/-! Theorem 13.1.2 (book Theorem 13.2): zero, negation, and integer multiples. -/
@[expose] public section
namespace ANTLocal.Ch13
universe u v
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

theorem module_basic_identities (c : R) (x : M) (k : ℤ) :
    (0 : R) • x = 0 ∧ c • (0 : M) = 0 ∧
    (-c) • x = -(c • x) ∧ -(c • x) = c • (-x) ∧
    (k • c) • x = k • (c • x) ∧ k • (c • x) = c • (k • x) := by
  sorry
end ANTLocal.Ch13
