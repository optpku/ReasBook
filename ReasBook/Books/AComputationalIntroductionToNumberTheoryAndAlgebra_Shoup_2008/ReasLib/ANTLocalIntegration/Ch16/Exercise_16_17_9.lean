/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
@[expose] public section
namespace ANTLocal.Ch16
theorem fraction_reduced_representation
    {D F : Type*} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Algebra D F] [IsFractionRing D F] :
    (∀ x : F, ∃ a b : D, b ≠ 0 ∧ IsRelPrime a b ∧
      x = algebraMap D F a / algebraMap D F b) ∧
    ∀ a b a' b' : D, b ≠ 0 → b' ≠ 0 → IsRelPrime a b →
      algebraMap D F a / algebraMap D F b =
        algebraMap D F a' / algebraMap D F b' →
      ∃ c : D, a' = c * a ∧ b' = c * b := by sorry
end ANTLocal.Ch16
