/-
Authors: Yankun Wang
-/

module
public import Mathlib.LinearAlgebra.Lagrange
@[expose] public section
open scoped BigOperators
namespace ANTLocal.Ch16
open Polynomial
noncomputable def lagrangeFormula {F : Type*} [Field F] {k : ℕ}
    (x y : Fin k → F) : F[X] := by
  classical
  exact ∑ i, C (y i * (∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹) *
    ∏ j ∈ Finset.univ.erase i, (X - C (x j))
theorem lagrangeFormula_spec {F : Type*} [Field F] {k : ℕ}
    (x y : Fin k → F) (hx : Function.Injective x) :
    (lagrangeFormula x y).degree < (k : WithBot ℕ) ∧
      (∀ i, (lagrangeFormula x y).eval (x i) = y i) ∧
      ∀ g : F[X], g.degree < (k : WithBot ℕ) →
        (∀ i, g.eval (x i) = y i) → g = lagrangeFormula x y := by
  sorry

/-- The interpolation hypotheses and congruences specialize the polynomial CRT
to the linear factors `X - C (x i)` (PDF p. 454). -/
theorem lagrangeFormula_linear_congruences {F : Type*} [Field F] {k : ℕ}
    (x y : Fin k → F) :
    (Pairwise (fun i j ↦ IsCoprime (X - C (x i)) (X - C (x j))) ↔
      Function.Injective x) ∧
    ∀ g : F[X], (∀ i, (X - C (x i)) ∣ g - C (y i)) ↔ (∀ i, g.eval (x i) = y i) := sorry

end ANTLocal.Ch16
