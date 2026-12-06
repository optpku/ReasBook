/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Polynomial.Derivative
@[expose] public section
open Polynomial
open scoped BigOperators
namespace ANTLocal.Ch16
theorem newton_powerSum_identities {R : Type*} [CommRing R] {l : ℕ}
    (a : Fin l → R) :
    let f : R[X] := ∏ i, (Polynomial.X - Polynomial.C (a i))
    let s : ℕ → R := fun j ↦ ∑ i, a i ^ j
    (∀ j : ℕ, 1 ≤ j → j ≤ l →
      s j + (∑ k ∈ Finset.Icc 1 (j - 1), f.coeff (l - k) * s (j - k)) +
        (j : R) * f.coeff (l - j) = 0) ∧
      ∀ j : ℕ, 1 ≤ j →
        s (j + l) + (∑ k ∈ Finset.Icc 1 l, f.coeff (l - k) * s (j + l - k)) = 0 := by sorry
end ANTLocal.Ch16
